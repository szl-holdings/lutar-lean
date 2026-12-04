#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# (c) 2026 Lutar, Stephen P. - SZL Holdings - ORCID 0009-0001-0110-4173
"""Adversarial tests for the claims-manifest v2 validator (fail-closed)."""

from __future__ import annotations

import copy
import json
from pathlib import Path

import pytest

import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from tools import build_claims_manifest  # noqa: E402
V2_PATH = ROOT / "claims" / "claims-manifest.v2.json"
V1_PATH = ROOT / "claims" / "locked-formulas.v1.json"


@pytest.fixture()
def pair():
    manifest = json.loads(V2_PATH.read_text(encoding="utf-8"))
    tier1 = json.loads(V1_PATH.read_text(encoding="utf-8"))
    return manifest, tier1


def _claim(manifest, cid):
    return next(c for c in manifest["claims"] if c["claim_id"] == cid)


def test_real_manifest_is_coherent(pair):
    manifest, tier1 = pair
    assert build_claims_manifest.validate(manifest, tier1) == []


def test_removal_of_theorem_u_qualifier_fails(pair):
    manifest, tier1 = pair
    _claim(manifest, "THEOREM-U").pop("required_qualifier")
    violations = build_claims_manifest.validate(manifest, tier1)
    assert any("qualifier" in v for v in violations)


def test_qualifier_hidden_in_ignored_field_still_fails(pair):
    manifest, tier1 = pair
    claim = _claim(manifest, "THEOREM-U")
    claim.pop("required_qualifier")
    claim["notes_ignored_field"] = "TheoremU"  # a qualifier mentioned elsewhere is not a qualifier
    violations = build_claims_manifest.validate(manifest, tier1)
    assert any("qualifier" in v for v in violations)


def test_conjecture_marked_proven_fails(pair):
    manifest, tier1 = pair
    claim = _claim(manifest, "CONJECTURE-1")
    claim["status"] = "REAL_CONDITIONAL"
    claim["required_qualifier"] = "TheoremU"
    violations = build_claims_manifest.validate(manifest, tier1)
    assert any("CONJECTURE-1 must stay OPEN" in v for v in violations)


def test_conjecture_machine_status_removed_fails(pair):
    manifest, tier1 = pair
    _claim(manifest, "CONJECTURE-1").pop("machine_checked_status")
    violations = build_claims_manifest.validate(manifest, tier1)
    assert any("CONJECTURE-1" in v for v in violations)


def test_conjecture_counterexample_drift_vs_tier1_fails(pair):
    manifest, tier1 = pair
    _claim(manifest, "CONJECTURE-1")["counterexample"] = "some_other_example"
    violations = build_claims_manifest.validate(manifest, tier1)
    assert any("counterexample disagrees" in v for v in violations)


def test_false_as_stated_without_refutation_fails(pair):
    manifest, tier1 = pair
    _claim(manifest, "AXIOM-PINSKER").pop("refutation")
    violations = build_claims_manifest.validate(manifest, tier1)
    assert any("refutation" in v for v in violations)


def test_false_as_stated_marked_valid_fails(pair):
    manifest, tier1 = pair
    _claim(manifest, "AXIOM-PINSKER")["status"] = "REAL_CONDITIONAL"
    violations = build_claims_manifest.validate(manifest, tier1)
    assert any("status" in v for v in violations)


def test_tier1_claim_duplicated_into_v2_fails(pair):
    manifest, tier1 = pair
    manifest["claims"].append(
        {"claim_id": "F1", "tier": "experimental", "status": "REAL_CONDITIONAL", "provenance": "x", "status_authority": "DECLARED_NOT_EVIDENCE"}
    )
    violations = build_claims_manifest.validate(manifest, tier1)
    assert any("Tier 1 locked" in v for v in violations)


def test_duplicate_claim_ids_fail(pair):
    manifest, tier1 = pair
    dup = copy.deepcopy(_claim(manifest, "CUT-2"))
    manifest["claims"].append(dup)
    violations = build_claims_manifest.validate(manifest, tier1)
    assert any("duplicate claim_id" in v for v in violations)


def test_lowercase_claim_id_fails(pair):
    manifest, tier1 = pair
    claim = _claim(manifest, "CUT-2")
    claim["claim_id"] = "cut-2"
    violations = build_claims_manifest.validate(manifest, tier1)
    assert any("must match" in v for v in violations)


def test_missing_provenance_fails(pair):
    manifest, tier1 = pair
    _claim(manifest, "CUT-2").pop("provenance")
    violations = build_claims_manifest.validate(manifest, tier1)
    assert any("provenance" in v for v in violations)


def test_wrong_schema_fails(pair):
    manifest, tier1 = pair
    manifest["schema"] = "something.else/v9"
    violations = build_claims_manifest.validate(manifest, tier1)
    assert any("schema" in v for v in violations)


def test_missing_version_fails(pair):
    manifest, tier1 = pair
    manifest.pop("version")
    violations = build_claims_manifest.validate(manifest, tier1)
    assert any("version" in v for v in violations)


def test_frontier_claim_without_built_scope_fails(pair):
    manifest, tier1 = pair
    _claim(manifest, "FRONTIER-WAVES-11-17").pop("built_scope")
    violations = build_claims_manifest.validate(manifest, tier1)
    assert any("built_scope" in v for v in violations)


def test_cli_pass_on_real_manifest(tmp_path):
    repo = tmp_path / "repo"
    (repo / "claims").mkdir(parents=True)
    (repo / "claims" / "claims-manifest.v2.json").write_text(V2_PATH.read_text(encoding="utf-8"), encoding="utf-8")
    (repo / "claims" / "locked-formulas.v1.json").write_text(V1_PATH.read_text(encoding="utf-8"), encoding="utf-8")
    assert build_claims_manifest.main(["--repo-path", str(repo), "--json"]) == 0


def test_cli_fail_on_broken_manifest(tmp_path, pair):
    manifest, _ = pair
    _claim(manifest, "THEOREM-U").pop("required_qualifier")
    repo = tmp_path / "repo"
    (repo / "claims").mkdir(parents=True)
    (repo / "claims" / "claims-manifest.v2.json").write_text(json.dumps(manifest), encoding="utf-8")
    (repo / "claims" / "locked-formulas.v1.json").write_text(V1_PATH.read_text(encoding="utf-8"), encoding="utf-8")
    assert build_claims_manifest.main(["--repo-path", str(repo), "--json"]) == 1
