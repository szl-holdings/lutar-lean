#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# (c) 2026 Lutar, Stephen P. - SZL Holdings - ORCID 0009-0001-0110-4173
"""Adversarial tests for the repair sandbox (fail-closed, untrusted candidates)."""

from __future__ import annotations

import json
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from tools import repair_sandbox  # noqa: E402
STUBS = ROOT / "tests" / "fixtures" / "repair_sandbox"

MODULE_TEXT = "theorem target : True := by sorry\n"


def build_repo(tmp_path: Path) -> Path:
    root = tmp_path / "repo"
    root.mkdir()
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
    (root / "M.lean").write_text(MODULE_TEXT, encoding="utf-8")
    return root


def run(root: Path, ledger: Path, engine=None, elaborator=None):
    return repair_sandbox.run_attempt(
        root,
        root / "M.lean",
        "target",
        engine,
        elaborator or [],
        ledger,
        timeout_s=30,
    )


def test_no_engine_refuses_with_distinct_exit_and_ledger(tmp_path, capsys):
    root = build_repo(tmp_path)
    ledger = tmp_path / "attempts.jsonl"
    code = repair_sandbox.main(
        ["--repo-path", str(root), "--module", "M.lean", "--statement", "target", "--ledger", str(ledger)]
    )
    assert code == 3
    lines = ledger.read_text(encoding="utf-8").splitlines()
    assert len(lines) == 1
    record = json.loads(lines[0])
    assert record["status"] == "NO_ENGINE_CONFIGURED"
    assert record["statement"] == "target"
    assert record["pins"]["lean_toolchain"] == "leanprover/lean4:v4.35.0"
    assert len(record["frozen_block_sha256"]) == 64
    capsys.readouterr()


def test_engine_without_elaborator_is_config_error(tmp_path):
    root = build_repo(tmp_path)
    code = repair_sandbox.main(
        [
            "--repo-path", str(root), "--module", "M.lean", "--statement", "target",
            "--engine-script", str(STUBS / "stub_engine.py"),
            "--ledger", str(tmp_path / "attempts.jsonl"),
        ]
    )
    assert code == 2


def test_elaboration_failure_rejects(tmp_path):
    root = build_repo(tmp_path)
    ledger = tmp_path / "attempts.jsonl"
    record = run(
        root, ledger,
        engine=STUBS / "stub_engine.py",
        elaborator=[sys.executable, str(STUBS / "stub_elaborator_fail.py")],
    )
    assert record["status"] == "REJECTED"
    assert "exited" in record["reason"]
    assert record["diff"]
    source_unchanged = (root / "M.lean").read_text(encoding="utf-8") == MODULE_TEXT
    assert source_unchanged, "the sandbox must never write the source tree"


def test_acceptance_is_untrusted_candidate_only(tmp_path):
    root = build_repo(tmp_path)
    ledger = tmp_path / "attempts.jsonl"
    record = run(
        root, ledger,
        engine=STUBS / "stub_engine.py",
        elaborator=[sys.executable, str(STUBS / "stub_elaborator_ok.py")],
    )
    assert record["status"] == "ACCEPTED_CANDIDATE_UNTRUSTED"
    assert record["axioms_reported"] == ["propext", "Classical.choice", "Quot.sound"]
    assert "NOT a repo theorem" in record["note"]
    assert record["diff"]
    assert (root / "M.lean").read_text(encoding="utf-8") == MODULE_TEXT


def _run_full(tmp_path, engine_name, elaborator_name):
    root = tmp_path / f"repo_{engine_name}_{elaborator_name}"
    root.mkdir()
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
    (root / "M.lean").write_text(MODULE_TEXT, encoding="utf-8")
    ledger = tmp_path / f"ledger_{engine_name}_{elaborator_name}.jsonl"
    record = repair_sandbox.run_attempt(
        root,
        root / "M.lean",
        "target",
        STUBS / engine_name,
        [sys.executable, str(STUBS / elaborator_name)],
        ledger,
        timeout_s=30,
    )
    return root, ledger, record


def test_native_decide_candidate_rejected(tmp_path):
    root, ledger, record = _run_full(tmp_path, "stub_engine_native_decide.py", "stub_elaborator_ok.py")
    assert record["status"] == "REJECTED"
    assert "native_decide" in record["reason"]
    assert (root / "M.lean").read_text(encoding="utf-8") == MODULE_TEXT


def test_statement_drift_candidate_rejected(tmp_path):
    root, ledger, record = _run_full(tmp_path, "stub_engine_drift.py", "stub_elaborator_ok.py")
    assert record["status"] == "REJECTED"
    assert "statement drift" in record["reason"]
    assert len(record["statement_head_sha256"]) == 64


def test_non_allowlisted_axiom_rejected(tmp_path):
    root, ledger, record = _run_full(tmp_path, "stub_engine.py", "stub_elaborator_bad_axiom.py")
    assert record["status"] == "REJECTED"
    assert "non-allowlisted" in record["reason"]


def test_ledger_is_append_only_and_crash_safe(tmp_path):
    root = build_repo(tmp_path)
    ledger = tmp_path / "attempts.jsonl"
    run(root, ledger, engine=STUBS / "stub_engine.py", elaborator=[sys.executable, str(STUBS / "stub_elaborator_fail.py")])
    run(root, ledger, engine=STUBS / "stub_engine.py", elaborator=[sys.executable, str(STUBS / "stub_elaborator_fail.py")])
    lines = ledger.read_text(encoding="utf-8").splitlines()
    assert len(lines) == 2
    for line in lines:
        json.loads(line)  # every line parses on its own


def test_missing_toolchain_pin_is_config_error(tmp_path):
    root = build_repo(tmp_path)
    (root / "lean-toolchain").unlink()
    code = repair_sandbox.main(
        [
            "--repo-path", str(root), "--module", "M.lean", "--statement", "target",
            "--engine-script", str(STUBS / "stub_engine.py"),
            "--elaborator", "true",
            "--ledger", str(tmp_path / "attempts.jsonl"),
        ]
    )
    assert code == 2


def test_missing_statement_is_config_error(tmp_path):
    root = build_repo(tmp_path)
    code = repair_sandbox.main(
        [
            "--repo-path", str(root), "--module", "M.lean", "--statement", "nope",
            "--engine-script", str(STUBS / "stub_engine.py"),
            "--elaborator", "true",
            "--ledger", str(tmp_path / "attempts.jsonl"),
        ]
    )
    assert code == 2
