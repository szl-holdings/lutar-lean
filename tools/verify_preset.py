#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# (c) 2026 Lutar, Stephen P. - SZL Holdings - ORCID 0009-0001-0110-4173
"""One-command evaluator verification preset for lutar-lean (absorb move 3).

Runs the offline, text-level checks that an external evaluator can replay
without a Lean toolchain, and emits one machine-readable verdict:

  1. claims-manifest v2 coherence (tools/build_claims_manifest.py logic);
  2. text-level tiered honesty inventory (tools/tiered_honesty_verifier.py);
  3. toolchain and Mathlib pin presence (lean-toolchain, lakefile.lean,
     lake-manifest.json agree that a single pinned toolchain is in use).

CLAIM GUARD (binding): this preset is NOT the lake-build gate and NOT a
PutnamBench-equivalent certification. A PASS here means exactly: the offline
checks above ran and held on this tree. Kernel truth for the locked-8 stays
with the lake-build Locked-8 axiom guard; a full kernel pass/fail requires
the Lean CI jobs. The negative-fixture self-tests under
tests/fixtures/verification_preset (plus the sorry-bearing case written to a
temporary file by tests/test_tiered_honesty_verifier.py, so the repo-wide
sorry baseline stays untouched) prove the underlying checkers catch hidden
sorries, undeclared axioms, native_decide, and toolchain-pin drift on
controlled inputs; they do not prove anything about the real corpus.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, Dict, List

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from tools import build_claims_manifest, tiered_honesty_verifier  # noqa: E402


def _check_pins(root: Path) -> List[str]:
    problems: List[str] = []
    try:
        toolchain = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
        lakefile = (root / "lakefile.lean").read_text(encoding="utf-8")
        manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return [f"pin inputs unreadable or malformed: {exc}"]
    if "leanprover/lean4:" not in toolchain:
        problems.append(f"lean-toolchain does not pin a leanprover toolchain: {toolchain!r}")
    if "require mathlib from git" not in lakefile:
        problems.append("lakefile.lean does not contain a Mathlib require")
    if not any(p.get("name") == "mathlib" for p in manifest.get("packages", [])):
        problems.append("lake-manifest.json has no mathlib package")
    return problems


def run_preset(root: Path, source_globs: List[str] | None = None) -> Dict[str, Any]:
    """Run all offline checks. Each check is PASS, FAIL, or ERROR.

    ERROR means the check could not run (missing/unreadable/malformed inputs);
    an ERROR is never a PASS and never masks a FAIL from another check.
    """
    checks: List[Dict[str, Any]] = []

    manifest_path = root / "claims" / "claims-manifest.v2.json"
    tier1_path = root / "claims" / "locked-formulas.v1.json"
    try:
        manifest = build_claims_manifest._load_json(manifest_path)
        tier1 = build_claims_manifest._load_json(tier1_path)
        violations = build_claims_manifest.validate(manifest, tier1)
        checks.append(
            {
                "name": "claims_manifest_v2_coherence",
                "status": "PASS" if not violations else "FAIL",
                "detail": violations,
            }
        )
    except ValueError as exc:
        checks.append({"name": "claims_manifest_v2_coherence", "status": "ERROR", "detail": str(exc)})

    try:
        receipt = tiered_honesty_verifier.build_inventory(root, source_globs or ["Lutar/**/*.lean", "Main.lean", "Showcase/**/*.lean"])
        checks.append(
            {
                "name": "tiered_text_inventory",
                "status": "PASS",
                "detail": {
                    "scope": receipt["scope"],
                    "module_count": receipt["module_count"],
                    "sorry_bearing_modules": len(receipt["sorry_bearing_modules"]),
                    "axiom_declaring_modules": len(receipt["axiom_declaring_modules"]),
                    "native_decide_modules": len(receipt["native_decide_modules"]),
                },
            }
        )
    except ValueError as exc:
        receipt = None
        checks.append({"name": "tiered_text_inventory", "status": "ERROR", "detail": str(exc)})

    pin_problems = _check_pins(root)
    checks.append(
        {
            "name": "toolchain_mathlib_pins",
            "status": "PASS" if not pin_problems else "FAIL",
            "detail": pin_problems,
        }
    )

    verdict = "PASS" if all(c["status"] == "PASS" for c in checks) else "FAIL"
    return {
        "preset": "lutar-verify/v1",
        "repo_path": str(root),
        "verdict": verdict,
        "errors": [c["name"] for c in checks if c["status"] == "ERROR"],
        "checks": checks,
        "scope_disclosure": (
            "Offline text-level preset. NOT the lake-build kernel gate, NOT a benchmark "
            "certification. Kernel truth: lake-build Locked-8 guard and Lean CI jobs."
        ),
        "inventory_receipt": receipt,
    }


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-path", default=".")
    parser.add_argument("--out", default=None, help="write verdict JSON here (stdout if omitted)")
    parser.add_argument("--strict", action="store_true", help="exit 1 unless verdict is PASS; exit 2 on tool/config errors")
    args = parser.parse_args(argv)

    root = Path(args.repo_path)
    if not root.is_dir():
        print(f"CONFIG_ERROR: repo path is not a directory: {root}", file=sys.stderr)
        return 2

    result = run_preset(root)
    blob = json.dumps(result, indent=1, sort_keys=True)
    if args.out:
        Path(args.out).write_text(blob + "\n", encoding="utf-8")
        print(f"wrote {args.out}: verdict {result['verdict']}")
    else:
        print(blob)
    print(f"lutar-verify preset verdict: {result['verdict']}", file=sys.stderr)
    if result.get("errors"):
        # a check that could not run is a tool error, never an advisory pass
        return 2
    if args.strict and result["verdict"] != "PASS":
        # exit 1 = contract violation under strict mode; exit 2 is reserved for
        # tool/configuration errors below
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
