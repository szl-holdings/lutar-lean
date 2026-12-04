#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# (c) 2026 Lutar, Stephen P. - SZL Holdings - ORCID 0009-0001-0110-4173
"""Statement-indexed advisory novelty report against a supplied Mathlib index (absorb move 5).

For every Tier 2 frontier claim in claims/claims-manifest.v2.json that carries
theorem declarations, this tool screens the claim's statement text against a
USER-SUPPLIED Mathlib declaration index (JSON) using character shingle Jaccard
similarity, and reports the nearest index entries with their similarity.

Verdict labels are deliberately the SAME vocabulary as the existing
conjecture-factory screen (.github/scripts/conjecture_novelty.py), which stays
the authoritative implementation of that vocabulary:

  possible-duplicate       local max similarity >= threshold
  no-near-duplicate-found  nothing at/above threshold was reachable in THIS index
  inconclusive             no claim text or no index entries could be screened

CLAIM GUARD (binding): this is an ADVISORY statement-similarity screen against
the EXACT supplied index, not a search of all Mathlib and not proof of novelty,
priority, originality, or absence of an equivalent theorem. The index must
declare its own provenance (schema, revision, generation method); an index
without provenance is refused because an unversioned index must never be
mistaken for coverage. Near matches are REPORTED, never adjudicated.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path
from typing import Any, Dict, List

INDEX_SCHEMA = "szl.lutar.mathlib-index/v1"


def _shingles(text: str, n: int = 5) -> set[str]:
    normalized = " ".join(text.lower().split())
    if len(normalized) < n:
        return {normalized} if normalized else set()
    return {normalized[i : i + n] for i in range(len(normalized) - n + 1)}


def jaccard(a: set[str], b: set[str]) -> float:
    if not a or not b:
        return 0.0
    return len(a & b) / len(a | b)


def load_index(path: Path) -> Dict[str, Any]:
    raw = path.read_text(encoding="utf-8")
    try:
        index = json.loads(raw)
    except json.JSONDecodeError as exc:
        raise ValueError(f"index is not valid JSON: {exc}") from exc
    if index.get("schema") != INDEX_SCHEMA:
        raise ValueError(f"index schema must be {INDEX_SCHEMA} (with provenance), got {index.get('schema')!r}")
    for field in ("revision", "generated_by", "coverage_note"):
        if not index.get(field):
            raise ValueError(f"index is missing provenance field {field!r}; unversioned indexes are refused")
    entries = index.get("entries")
    if not isinstance(entries, list):
        raise ValueError("index entries must be a list")
    for entry in entries:
        if not isinstance(entry, dict) or not entry.get("name"):
            raise ValueError("every index entry must be an object with a name")
    index["index_sha256"] = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    return index


def screen_claims(manifest_path: Path, index_path: Path, threshold: float, top_k: int) -> Dict[str, Any]:
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    index = load_index(index_path)
    index_shingles = [
        (entry["name"], _shingles(entry["name"] + " " + str(entry.get("signature", ""))))
        for entry in index["entries"]
    ]

    results: List[Dict[str, Any]] = []
    for claim in manifest.get("claims", []):
        decls = claim.get("theorem_declarations") or []
        statement_text = str(claim.get("exact_statement_scope") or claim.get("name") or "")
        if not decls and not statement_text:
            results.append(
                {"claim_id": claim.get("claim_id"), "verdict": "inconclusive", "reason": "no screenable text"}
            )
            continue
        text = statement_text + " " + " ".join(str(d) for d in decls)
        target = _shingles(text)
        if not target or not index_shingles:
            results.append(
                {"claim_id": claim.get("claim_id"), "verdict": "inconclusive", "reason": "no screenable text or empty index"}
            )
            continue
        scored = sorted(
            ((name, jaccard(target, sh)) for name, sh in index_shingles),
            key=lambda pair: pair[1],
            reverse=True,
        )
        best_name, best_score = scored[0]
        verdict = (
            "possible-duplicate" if best_score >= threshold else "no-near-duplicate-found"
        )
        results.append(
            {
                "claim_id": claim.get("claim_id"),
                "verdict": verdict,
                "best_match": best_name,
                "best_similarity": round(best_score, 6),
                "nearest": [
                    {"name": name, "similarity": round(score, 6)} for name, score in scored[:top_k]
                ],
            }
        )

    return {
        "schema": "szl.lutar.mathlib-novelty-report/v1",
        "advisory": True,
        "verdict_vocabulary": "shared with .github/scripts/conjecture_novelty.py (screen, not proof)",
        "claim_guard": (
            "ADVISORY similarity screen against the exact supplied index only; not a search of "
            "all Mathlib; not proof of novelty, priority, or originality; near matches are "
            "reported, never adjudicated"
        ),
        "index_provenance": {
            "schema": index["schema"],
            "revision": index["revision"],
            "generated_by": index["generated_by"],
            "coverage_note": index["coverage_note"],
            "index_sha256": index["index_sha256"],
            "entry_count": len(index["entries"]),
        },
        "similarity_method": "character 5-gram shingle Jaccard over name+signature vs claim text",
        "normalization_limits": "lowercase + whitespace collapse only; no unicode folding, no synonym awareness",
        "threshold": threshold,
        "results": results,
    }


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", default="claims/claims-manifest.v2.json")
    parser.add_argument("--index", required=True, help="path to the Mathlib declaration index JSON")
    parser.add_argument("--threshold", type=float, default=0.3)
    parser.add_argument("--top-k", type=int, default=3)
    parser.add_argument("--out", default=None)
    args = parser.parse_args(argv)

    try:
        report = screen_claims(Path(args.manifest), Path(args.index), args.threshold, args.top_k)
    except ValueError as exc:
        print(f"NOVELTY_REPORT_FAIL_CLOSED: {exc}", file=sys.stderr)
        return 1
    blob = json.dumps(report, indent=1, sort_keys=True)
    if args.out:
        Path(args.out).write_text(blob + "\n", encoding="utf-8")
        print(f"wrote {args.out}")
    else:
        print(blob)
    return 0


if __name__ == "__main__":
    sys.exit(main())
