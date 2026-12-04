#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# (c) 2026 Lutar, Stephen P. - SZL Holdings - ORCID 0009-0001-0110-4173
"""Adversarial tests for the text-level tiered honesty inventory (fail-closed)."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from tools import tiered_honesty_verifier  # noqa: E402
FIXTURES = ROOT / "tests" / "fixtures" / "verification_preset"

LAKEFILE = """import Lake
open Lake DSL

package «lutar» where
  require mathlib from git
    "https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0"

@[default_target]
lean_lib «Lutar» where
  roots := #[`Lutar]
"""


def build_mini_repo(tmp_path: Path) -> Path:
    root = tmp_path / "repo"
    root.mkdir()
    (root / "lakefile.lean").write_text(LAKEFILE, encoding="utf-8")
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
    manifest = {"version": "1.1.0", "packages": [{"name": "mathlib", "rev": "abc123def456"}]}
    (root / "lake-manifest.json").write_text(json.dumps(manifest), encoding="utf-8")
    (root / "Lutar").mkdir()
    (root / "Lutar" / "A.lean").write_text(
        "theorem clean : True := trivial\n", encoding="utf-8"
    )
    (root / "Lutar" / "B").mkdir()
    (root / "Lutar" / "B" / "B.lean").write_text(
        "theorem sorrying : True := by sorry\n", encoding="utf-8"
    )
    (root / "Showcase").mkdir()
    (root / "Showcase" / "S.lean").write_text(
        "axiom decl_ax : False\ndef d : Bool := native_decide\n", encoding="utf-8"
    )
    return root


def test_inventory_classifies_mini_repo(tmp_path):
    root = build_mini_repo(tmp_path)
    receipt = tiered_honesty_verifier.build_inventory(root, ["Lutar/**/*.lean", "Showcase/**/*.lean"])
    assert receipt["scope"] == "TEXT_LEVEL_INVENTORY_NO_KERNEL_REPLAY"
    assert receipt["module_count"] == 3
    assert receipt["in_default_build_inferred_count"] == 2
    assert receipt["outside_default_build_inferred_count"] == 1
    assert [m["path"] for m in receipt["sorry_bearing_modules"]] == ["Lutar/B/B.lean"]
    assert receipt["axiom_declaring_modules"][0]["path"] == "Showcase/S.lean"
    assert receipt["native_decide_modules"] == ["Showcase/S.lean"]
    assert receipt["mathlib_rev"] == "abc123def456"
    assert receipt["lean_toolchain"] == "leanprover/lean4:v4.35.0"
    assert set(receipt["input_hashes"]) == {
        "lakefile_lean_sha256",
        "lake_manifest_sha256",
        "lean_toolchain_sha256",
    }
    assert "NON_EXHAUSTIVE" in receipt["detection_limits"]["sorry_detection"]
    assert receipt["default_targets_inferred"][0]["lib"] == "Lutar"
    # every module records its own sha256 and the inferred-build label
    for module in receipt["modules"]:
        assert len(module["sha256"]) == 64
        assert module["build_membership_evidence"] == "INFERRED_FROM_LAKEFILE_TEXT_NOT_OBSERVED"


def test_inventory_is_deterministic(tmp_path):
    root = build_mini_repo(tmp_path)
    a = tiered_honesty_verifier.build_inventory(root, ["Lutar/**/*.lean", "Showcase/**/*.lean"])
    b = tiered_honesty_verifier.build_inventory(root, ["Lutar/**/*.lean", "Showcase/**/*.lean"])
    assert json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)


def test_missing_lakefile_fails_closed(tmp_path):
    root = build_mini_repo(tmp_path)
    (root / "lakefile.lean").unlink()
    with pytest.raises(ValueError):
        tiered_honesty_verifier.build_inventory(root, ["Lutar/**/*.lean"])


def test_lakefile_without_default_targets_fails_closed(tmp_path):
    root = build_mini_repo(tmp_path)
    (root / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")
    with pytest.raises(ValueError):
        tiered_honesty_verifier.build_inventory(root, ["Lutar/**/*.lean"])


def test_manifest_without_mathlib_fails_closed(tmp_path):
    root = build_mini_repo(tmp_path)
    (root / "lake-manifest.json").write_text(json.dumps({"packages": []}), encoding="utf-8")
    with pytest.raises(ValueError):
        tiered_honesty_verifier.build_inventory(root, ["Lutar/**/*.lean"])


def test_malformed_manifest_fails_closed(tmp_path):
    root = build_mini_repo(tmp_path)
    (root / "lake-manifest.json").write_text("{ not json", encoding="utf-8")
    with pytest.raises(ValueError):
        tiered_honesty_verifier.build_inventory(root, ["Lutar/**/*.lean"])


def test_fixture_hidden_sorry_documented_false_positives():
    receipt = tiered_honesty_verifier.classify_module(
        FIXTURES / "hidden_sorry.lean", FIXTURES.parent.parent, []
    )
    # one REAL sorry plus two documented text-classifier false positives
    # (the word inside a block comment and inside a string literal)
    assert receipt["sorry_count_textual"] == 3
    assert 4 in receipt["sorry_line_numbers"]  # the real proof-line sorry


def test_fixture_new_axiom_detected():
    receipt = tiered_honesty_verifier.classify_module(
        FIXTURES / "new_axiom.lean", FIXTURES.parent.parent, []
    )
    assert receipt["axiom_declarations_textual"] == ["fixture_undeclared_axiom"]


def test_fixture_native_decide_detected_without_comment_false_positive():
    receipt = tiered_honesty_verifier.classify_module(
        FIXTURES / "native_decide.lean", FIXTURES.parent.parent, []
    )
    # the fixture comment mentions native_decide (line 1) and the use is line 4;
    # the textual flag is boolean, so this asserts the USE is seen at all
    assert receipt["native_decide_used_textual"] is True


REAL_REPO = ROOT


@pytest.mark.skipif(not (REAL_REPO / "Lutar").is_dir(), reason="real Lean corpus not present locally")
def test_inventory_on_real_repository():
    receipt = tiered_honesty_verifier.build_inventory(
        REAL_REPO, ["Lutar/**/*.lean", "Main.lean", "Showcase/**/*.lean"]
    )
    assert receipt["module_count"] > 50
    assert receipt["sorry_bearing_modules"], "the real corpus is known to carry tracked sorries"
    assert receipt["axiom_declaring_modules"], "the real corpus declares axioms (disclosed in README)"
    assert receipt["mathlib_rev"]
