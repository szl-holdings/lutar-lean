#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# (c) 2026 Lutar, Stephen P. - SZL Holdings - ORCID 0009-0001-0110-4173
"""Adversarial tests for the advisory Mathlib-index novelty report (fail-closed)."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from tools import mathlib_novelty_report  # noqa: E402
INDEX_PATH = ROOT / "tests" / "fixtures" / "novelty" / "mathlib_mini_index.json"
V2_PATH = ROOT / "claims" / "claims-manifest.v2.json"


def _index_with(entries, **overrides):
    base = {
        "schema": "szl.lutar.mathlib-index/v1",
        "revision": "demo-rev",
        "generated_by": "demo",
        "coverage_note": "demo",
        "entries": entries,
    }
    base.update(overrides)
    return base


def test_report_against_fixture_index():
    report = mathlib_novelty_report.screen_claims(V2_PATH, INDEX_PATH, threshold=0.3, top_k=2)
    assert report["advisory"] is True
    assert report["index_provenance"]["index_sha256"]
    assert report["index_provenance"]["entry_count"] == 3
    assert report["index_provenance"]["revision"].startswith("mathlib4@")
    vocab = {"possible-duplicate", "no-near-duplicate-found", "inconclusive"}
    for result in report["results"]:
        assert result["verdict"] in vocab
    # the screen must report near matches, never a binary novelty verdict
    assert all("best_match" in r for r in report["results"] if r["verdict"] != "inconclusive")


def test_exact_match_is_possible_duplicate(tmp_path):
    index = tmp_path / "index.json"
    index.write_text(json.dumps(_index_with([
        {"name": "List.map_eq_map", "signature": "List.map f = List.map f"}
    ])), encoding="utf-8")
    manifest = tmp_path / "manifest.json"
    manifest.write_text(json.dumps({
        "schema": "szl.lutar.claims-manifest/v2",
        "claims": [{
            "claim_id": "DEMO",
            "name": "Map determinism",
            "exact_statement_scope": "List.map f = List.map f",
            "theorem_declarations": ["map_det"],
            "tier": "experimental",
            "status": "REAL_CONDITIONAL",
            "provenance": "test",
            "status_authority": "DECLARED_NOT_EVIDENCE",
            "required_qualifier": "TheoremU",
        }],
    }), encoding="utf-8")
    report = mathlib_novelty_report.screen_claims(manifest, index, threshold=0.3, top_k=1)
    assert report["results"][0]["verdict"] == "possible-duplicate"
    assert report["results"][0]["best_match"] == "List.map_eq_map"


def test_unrelated_statement_is_no_near_duplicate(tmp_path):
    index = tmp_path / "index.json"
    index.write_text(json.dumps(_index_with([
        {"name": "Totally_Unrelated_Lemma", "signature": "about something else entirely different"}
    ])), encoding="utf-8")
    manifest = tmp_path / "manifest.json"
    manifest.write_text(json.dumps({
        "schema": "szl.lutar.claims-manifest/v2",
        "claims": [{
            "claim_id": "DEMO2",
            "name": "Map determinism",
            "exact_statement_scope": "List.map f = List.map f",
            "theorem_declarations": [],
            "tier": "experimental",
            "status": "REAL_CONDITIONAL",
            "provenance": "test",
            "status_authority": "DECLARED_NOT_EVIDENCE",
            "required_qualifier": "TheoremU",
        }],
    }), encoding="utf-8")
    report = mathlib_novelty_report.screen_claims(manifest, index, threshold=0.3, top_k=1)
    assert report["results"][0]["verdict"] == "no-near-duplicate-found"


def test_index_without_provenance_refused(tmp_path):
    index = tmp_path / "index.json"
    raw = _index_with([{"name": "A"}])
    raw.pop("revision")
    index.write_text(json.dumps(raw), encoding="utf-8")
    with pytest.raises(ValueError):
        mathlib_novelty_report.screen_claims(V2_PATH, index, threshold=0.3, top_k=1)


def test_index_with_wrong_schema_refused(tmp_path):
    index = tmp_path / "index.json"
    index.write_text(json.dumps(_index_with([{"name": "A"}], schema="other/v1")), encoding="utf-8")
    with pytest.raises(ValueError):
        mathlib_novelty_report.screen_claims(V2_PATH, index, threshold=0.3, top_k=1)


def test_malformed_index_refused(tmp_path):
    index = tmp_path / "index.json"
    index.write_text("{ not json", encoding="utf-8")
    with pytest.raises(ValueError):
        mathlib_novelty_report.screen_claims(V2_PATH, index, threshold=0.3, top_k=1)


def test_empty_index_cannot_prove_novelty(tmp_path):
    index = tmp_path / "index.json"
    index.write_text(json.dumps(_index_with([])), encoding="utf-8")
    report = mathlib_novelty_report.screen_claims(V2_PATH, index, threshold=0.3, top_k=1)
    assert all(r["verdict"] == "inconclusive" for r in report["results"])
