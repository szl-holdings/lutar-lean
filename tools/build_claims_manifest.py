#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# (c) 2026 Lutar, Stephen P. - SZL Holdings - ORCID 0009-0001-0110-4173
"""Validate the Tier 2 claims manifest (claims/claims-manifest.v2.json).

This is the machine-readable claim-boundary validator for absorb move 2
(Kimi advisory nonce OUROBOROS-LOOP-STUDY002-LUTARLEAN-20261204-e4b7c2, move
rank 2). It validates ONLY manifest coherence: schema, qualifier discipline,
status vocabulary, and inheritance coherence with the Tier 1 manifest
(claims/locked-formulas.v1.json).

CLAIM GUARD (binding): a green validation proves NOTHING about mathematics.
It checks that claims are labeled, qualified, and coherent with the locked-8
manifest. Kernel truth for the locked surface stays in the lake-build
Locked-8 axiom guard; experimental theorem status stays with lake build and
the uncompiled census. No theorem becomes more or less true because this
validator ran. Fail-closed on any structural violation.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any, Dict, List, Tuple

ALLOWED_STATUSES = {
    "REAL_CONDITIONAL",
    "REAL_CONDITIONAL_ON_BRIDGE_AXIOMS",
    "CI_GREEN_WHERE_BUILT_NOT_LOCKED",
    "OPEN",
    "FALSE_AS_STATED",
}
ALLOWED_TIERS = {"experimental", "conjecture", "disclosed-axiom"}
SCHEMA = "szl.lutar.claims-manifest/v2"


def _load_json(path: Path) -> Any:
    try:
        with path.open(encoding="utf-8") as fh:
            return json.load(fh)
    except (OSError, json.JSONDecodeError) as exc:
        raise ValueError(f"cannot load {path}: {exc}") from exc


def validate(manifest: Dict[str, Any], tier1: Dict[str, Any]) -> List[str]:
    """Return a list of violation strings; empty list means the manifest is coherent."""
    violations: List[str] = []

    if manifest.get("schema") != SCHEMA:
        violations.append(f"schema must be {SCHEMA}, got {manifest.get('schema')!r}")
    if not isinstance(manifest.get("version"), str) or not manifest["version"]:
        violations.append("manifest must carry an explicit version")

    claims = manifest.get("claims")
    if not isinstance(claims, list) or not claims:
        violations.append("claims must be a non-empty list")
        return violations

    qualifier_rules = manifest.get("qualifier_rules", {})
    allowed_qualifiers = qualifier_rules.get("uniqueness_claims_require_one_of", [])
    if not isinstance(allowed_qualifiers, list) or not allowed_qualifiers:
        violations.append("qualifier_rules.uniqueness_claims_require_one_of must be a non-empty list")

    tier1_locked: List[str] = list(tier1.get("locked_ids", []))
    if not tier1_locked:
        violations.append("tier1 manifest has no locked_ids; cannot check inheritance")

    seen_ids = set()
    for claim in claims:
        if not isinstance(claim, dict):
            violations.append("claim entries must be objects")
            continue
        cid = claim.get("claim_id")
        if not cid:
            violations.append("claim entry without claim_id")
            continue
        if not re.fullmatch(r"[A-Z][A-Z0-9-]*", str(cid)):
            violations.append(f"claim_id {cid!r} must match [A-Z][A-Z0-9-]*")
        if cid in seen_ids:
            violations.append(f"duplicate claim_id {cid}")
        seen_ids.add(cid)
        if not claim.get("provenance"):
            violations.append(f"claim {cid} must carry provenance (statuses are declarations, not evidence)")
        if claim.get("status_authority") != "DECLARED_NOT_EVIDENCE":
            violations.append(f"claim {cid}: status_authority must be DECLARED_NOT_EVIDENCE")

        if cid in tier1_locked:
            violations.append(
                f"claim {cid} is Tier 1 locked and must live only in locked-formulas.v1.json"
            )

        tier = claim.get("tier")
        if tier not in ALLOWED_TIERS:
            violations.append(f"claim {cid}: tier {tier!r} not in {sorted(ALLOWED_TIERS)}")

        status = claim.get("status")
        if status not in ALLOWED_STATUSES:
            violations.append(f"claim {cid}: status {status!r} not in {sorted(ALLOWED_STATUSES)}")

        name = str(claim.get("name", ""))
        is_uniqueness = "uniqueness" in name.lower() or "unique" in name.lower()
        if is_uniqueness:
            qualifier = claim.get("required_qualifier")
            if status == "OPEN" or "FALSE_AS_STATED" in str(status):
                pass  # conjecture / false-as-stated entries carry the honest negative status
            elif status == "REAL_CONDITIONAL_ON_BRIDGE_AXIOMS":
                pass  # explicitly conditional on declared, cited bridge axioms
            elif qualifier not in allowed_qualifiers:
                violations.append(
                    f"uniqueness claim {cid} lacks a required qualifier "
                    f"(got {qualifier!r}, allowed {allowed_qualifiers})"
                )
            if status in {"REAL_CONDITIONAL", "REAL_CONDITIONAL_ON_BRIDGE_AXIOMS"} and "public_wording" not in claim:
                violations.append(f"conditional claim {cid} must carry public_wording")

        if status == "OPEN" and tier == "conjecture" and not claim.get("public_wording"):
            violations.append(f"open conjecture {cid} must carry public_wording")

        if status == "FALSE_AS_STATED":
            if not claim.get("refutation"):
                violations.append(f"false-as-stated claim {cid} must carry a refutation")

        if tier == "disclosed-axiom" and status != "FALSE_AS_STATED":
            violations.append(
                f"claim {cid}: disclosed-axiom tier requires status FALSE_AS_STATED, got {status!r}"
            )

        if tier == "experimental" and status == "CI_GREEN_WHERE_BUILT_NOT_LOCKED":
            if not claim.get("built_scope"):
                violations.append(f"ci-green-where-built claim {cid} must state its built_scope")
            if "locked" not in str(claim.get("never_counts_toward", "")):
                violations.append(
                    f"frontier claim {cid} must state never_counts_toward locked-8"
                )

    # Inheritance coherence: the v2 manifest must not re-lock or un-lock Tier 1.
    inherits = manifest.get("inherits", {})
    if list(inherits.get("tier1_locked_ids", [])) != tier1_locked:
        violations.append("inherits.tier1_locked_ids does not match tier1 locked_ids")
    if not inherits.get("tier1_manifest"):
        violations.append("inherits.tier1_manifest path missing")

    if manifest.get("lean_toolchain") != tier1.get("lean_toolchain"):
        violations.append("lean_toolchain disagrees with tier1 manifest")

    # Cross-manifest coherence: v2's Conjecture 1 entry must agree with the
    # v1 lambda declaration (status + counterexample), so the two manifests can
    # never drift into contradicting each other.
    v1_lambda = tier1.get("lambda", {})
    conj1 = next((c for c in claims if c.get("claim_id") == "CONJECTURE-1"), None)
    if conj1 is not None:
        if v1_lambda.get("status") != "CONJECTURE_1_OPEN_FALSE_AS_STATED":
            violations.append("tier1 lambda status changed shape; v2 Conjecture-1 coherence must be re-reviewed")
        if conj1.get("status") != "OPEN" or conj1.get("machine_checked_status") != "FALSE_AS_STATED":
            violations.append("CONJECTURE-1 must stay OPEN and FALSE_AS_STATED")
        if conj1.get("counterexample") != v1_lambda.get("counterexample"):
            violations.append("CONJECTURE-1 counterexample disagrees with tier1 lambda counterexample")

    if not manifest.get("provenance_note"):
        violations.append("manifest must carry the provenance_note (declarations, not evidence)")

    return violations


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-path", default=".", help="repository root")
    parser.add_argument(
        "--manifest",
        default=None,
        help="path to the v2 claims manifest (default: claims/claims-manifest.v2.json under repo root)",
    )
    parser.add_argument("--json", action="store_true", help="emit machine-readable verdict JSON")
    args = parser.parse_args(argv)

    root = Path(args.repo_path)
    manifest_path = Path(args.manifest) if args.manifest else root / "claims" / "claims-manifest.v2.json"
    tier1_path = root / "claims" / "locked-formulas.v1.json"

    checks: List[Tuple[str, str]] = []
    violations: List[str] = []
    try:
        manifest = _load_json(manifest_path)
        tier1 = _load_json(tier1_path)
        violations = validate(manifest, tier1)
        checks.append(("manifest_load", "OK"))
    except ValueError as exc:
        checks.append(("manifest_load", f"FAIL: {exc}"))
        violations.append(str(exc))

    verdict = "PASS" if not violations else "FAIL"
    if args.json:
        print(json.dumps({"verdict": verdict, "violations": violations, "checks": checks}, indent=1))
    else:
        for name, status in checks:
            print(f"{name}: {status}")
        for v in violations:
            print(f"VIOLATION: {v}")
        print(f"claims-manifest-v2 verdict: {verdict}")
    return 0 if verdict == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
