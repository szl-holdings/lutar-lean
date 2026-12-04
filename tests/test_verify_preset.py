#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# (c) 2026 Lutar, Stephen P. - SZL Holdings - ORCID 0009-0001-0110-4173
"""Adversarial tests for the evaluator verification preset (exit-code discipline)."""

from __future__ import annotations

import json
from pathlib import Path

import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from tools import verify_preset  # noqa: E402
V2_PATH = ROOT / "claims" / "claims-manifest.v2.json"
V1_PATH = ROOT / "claims" / "locked-formulas.v1.json"

LAKEFILE = """import Lake
open Lake DSL

package «lutar» where
  require mathlib from git
    "https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0"

@[default_target]
lean_lib «Lutar» where
  roots := #[`Lutar]
"""


def build_preset_repo(tmp_path: Path) -> Path:
    root = tmp_path / "repo"
    root.mkdir()
    (root / "lakefile.lean").write_text(LAKEFILE, encoding="utf-8")
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
    manifest = {"version": "1.1.0", "packages": [{"name": "mathlib", "rev": "abc123def456"}]}
    (root / "lake-manifest.json").write_text(json.dumps(manifest), encoding="utf-8")
    claims = root / "claims"
    claims.mkdir()
    (claims / "claims-manifest.v2.json").write_text(V2_PATH.read_text(encoding="utf-8"), encoding="utf-8")
    (claims / "locked-formulas.v1.json").write_text(V1_PATH.read_text(encoding="utf-8"), encoding="utf-8")
    lutar = root / "Lutar"
    lutar.mkdir()
    (lutar / "A.lean").write_text("theorem clean : True := trivial\n", encoding="utf-8")
    return root


def test_preset_passes_on_coherent_repo(tmp_path):
    root = build_preset_repo(tmp_path)
    result = verify_preset.run_preset(root, ["Lutar/**/*.lean"])
    assert result["verdict"] == "PASS"
    assert result["errors"] == []
    assert [c["name"] for c in result["checks"]] == [
        "claims_manifest_v2_coherence",
        "tiered_text_inventory",
        "toolchain_mathlib_pins",
    ]
    # the PASS must not read as kernel verification anywhere
    assert "NOT the lake-build kernel gate" in result["scope_disclosure"]


def test_preset_fails_on_toolchain_drift(tmp_path):
    root = build_preset_repo(tmp_path)
    (root / "lean-toolchain").write_text("whatever\n", encoding="utf-8")
    result = verify_preset.run_preset(root, ["Lutar/**/*.lean"])
    assert result["verdict"] == "FAIL"
    pin_check = next(c for c in result["checks"] if c["name"] == "toolchain_mathlib_pins")
    assert pin_check["status"] == "FAIL"


def test_preset_reports_error_not_fail_on_missing_manifest(tmp_path):
    root = build_preset_repo(tmp_path)
    (root / "claims" / "claims-manifest.v2.json").unlink()
    result = verify_preset.run_preset(root, ["Lutar/**/*.lean"])
    assert result["verdict"] == "FAIL"
    assert "claims_manifest_v2_coherence" in result["errors"]
    # an ERROR never masks the other checks
    assert next(c for c in result["checks"] if c["name"] == "tiered_text_inventory")["status"] == "PASS"


def test_exit_codes(tmp_path, capsys):
    root = build_preset_repo(tmp_path)
    assert verify_preset.main(["--repo-path", str(root)]) == 0

    (root / "lean-toolchain").write_text("drift\n", encoding="utf-8")
    # advisory default: FAIL is reported but the tool exits 0 unless --strict
    assert verify_preset.main(["--repo-path", str(root)]) == 0
    assert verify_preset.main(["--repo-path", str(root), "--strict"]) == 1

    (root / "claims" / "claims-manifest.v2.json").unlink()
    # a check that cannot run is a tool error: exit 2, strict or not
    assert verify_preset.main(["--repo-path", str(root)]) == 2
    assert verify_preset.main(["--repo-path", str(root), "--strict"]) == 2

    # nonexistent repo path is a configuration error
    assert verify_preset.main(["--repo-path", str(tmp_path / "nope")]) == 2
    capsys.readouterr()


def test_preset_deterministic_output(tmp_path):
    root = build_preset_repo(tmp_path)
    a = verify_preset.run_preset(root, ["Lutar/**/*.lean"])
    b = verify_preset.run_preset(root, ["Lutar/**/*.lean"])
    assert json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)
