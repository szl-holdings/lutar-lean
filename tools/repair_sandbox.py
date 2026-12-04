#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# (c) 2026 Lutar, Stephen P. - SZL Holdings - ORCID 0009-0001-0110-4173
"""Assumption-preserving repair sandbox for experimental Lean modules (absorb move 4).

An opt-in, fail-closed harness around EXTERNAL, UNTRUSTED proof candidates.
It freezes a declaration's statement bytes, asks a pluggable engine for a
candidate proof, elaborates the candidate in an ISOLATED temporary copy of the
module (never the source tree), requires a machine-parsable axiom report whose
axioms stay inside the allowlist, and records every attempt in an append-only
ledger with the candidate diff and the repository/toolchain pins.

CLAIM GUARD (binding): NO generated candidate is trusted or accepted as a
theorem by this harness. A harness-level ACCEPTED_CANDIDATE means exactly:
statement hash preserved, the configured elaboration command exited zero, and
the reported axioms stayed inside the allowlist. Nothing becomes a locked or
repo theorem without the normal owner-reviewed Lean CI and evidence path. No
prover engine is wired by default; the default engine refuses to run. A stub
success in tests proves harness behavior only.

Exit codes: 0 accepted-as-untrusted-candidate, 1 rejected (with ledger record),
2 tool/configuration error, 3 no engine configured.
"""
from __future__ import annotations

import argparse
import difflib
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional

TRUST_BASE = ("propext", "Classical.choice", "Quot.sound")
DECL_RE = re.compile(
    r"^(theorem|lemma|def|instance|example)\s+([A-Za-z_][A-Za-z0-9_'.]*)", re.MULTILINE
)


class SandboxError(Exception):
    """Tool/configuration error (exit 2)."""


@dataclass(frozen=True)
class Freeze:
    module_path: str
    statement_name: str
    block_bytes: bytes
    block_sha256: str


def _statement_head(block: str) -> str:
    """The statement text: declaration bytes up to the first ':=' (proof start).

    Whitespace is collapsed for the head comparison so a re-formatted but
    unchanged statement passes while any change to hypotheses or the name
    is drift and must fail.
    """
    cut = block.find(":=")
    head = block[:cut] if cut >= 0 else block.splitlines()[0] if block.strip() else ""
    return " ".join(head.split())


def freeze_statement(module_path: Path, statement_name: str) -> Freeze:
    """Freeze the exact declaration-block bytes for `statement_name`.

    The block runs from the `theorem|lemma|def|instance|example <name>` line to
    the next top-level declaration or EOF. The hash is over those exact bytes
    (no canonicalization: whitespace changes to the statement are drift by
    definition and must fail).
    """
    text = module_path.read_text(encoding="utf-8")
    start = None
    for m in DECL_RE.finditer(text):
        if m.group(2) == statement_name:
            start = m.start()
            break
    if start is None:
        raise SandboxError(f"statement {statement_name!r} not found in {module_path}")
    next_m = DECL_RE.search(text, m.end())
    end = next_m.start() if next_m else len(text)
    block = text[start:end].encode("utf-8")
    return Freeze(
        module_path=module_path.as_posix(),
        statement_name=statement_name,
        block_bytes=block,
        block_sha256=hashlib.sha256(block).hexdigest(),
    )


def _pins(root: Path) -> Dict[str, str]:
    try:
        toolchain = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    except OSError as exc:
        raise SandboxError(f"missing lean-toolchain pin: {exc}") from exc
    return {
        "lean_toolchain": toolchain,
        "lean_toolchain_sha256": hashlib.sha256(toolchain.encode("utf-8")).hexdigest(),
    }


def run_engine(engine_script: Path, payload: Dict[str, Any], timeout_s: int) -> str:
    """Run an EXTERNAL engine script. Its output is UNTRUSTED candidate text."""
    try:
        proc = subprocess.run(
            [sys.executable, str(engine_script)],
            input=json.dumps(payload),
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise SandboxError(f"engine failed to run: {exc}") from exc
    if proc.returncode != 0:
        raise SandboxError(f"engine exited {proc.returncode}: {proc.stderr.strip()[:400]}")
    return proc.stdout


def elaborate_candidate(
    elaborator_cmd: List[str], workdir: Path, timeout_s: int
) -> Dict[str, Any]:
    """Run the elaboration command in the isolated workdir.

    The command must exit 0 AND print a machine-parsable axiom report on the
    last line: {"axioms": ["..."]}. Anything else is rejection or tool error.
    """
    try:
        proc = subprocess.run(
            elaborator_cmd,
            cwd=workdir,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise SandboxError(f"elaborator failed to run: {exc}") from exc
    if proc.returncode != 0:
        return {"elaborated": False, "reason": f"elaborator exited {proc.returncode}"}
    lines = [ln for ln in proc.stdout.strip().splitlines() if ln.strip()]
    if not lines:
        raise SandboxError("elaborator exited 0 with no axiom report line")
    try:
        report = json.loads(lines[-1])
    except json.JSONDecodeError as exc:
        raise SandboxError(f"axiom report not machine-parsable: {exc}") from exc
    axioms = report.get("axioms")
    if not isinstance(axioms, list) or not all(isinstance(a, str) for a in axioms):
        raise SandboxError("axiom report must be a JSON object with an 'axioms' list of strings")
    return {"elaborated": True, "axioms": axioms}


def append_ledger(ledger_path: Path, record: Dict[str, Any]) -> None:
    """Append one attempt record. Crash-safe: single line, flushed on write."""
    ledger_path.parent.mkdir(parents=True, exist_ok=True)
    with ledger_path.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(record, sort_keys=True) + "\n")
        fh.flush()


def run_attempt(
    root: Path,
    module: Path,
    statement_name: str,
    engine_script: Optional[Path],
    elaborator_cmd: List[str],
    ledger_path: Path,
    timeout_s: int,
) -> Dict[str, Any]:
    """One full sandboxed attempt. Returns the record; caller maps to exit codes."""
    pins = _pins(root)
    freeze = freeze_statement(module, statement_name)

    if engine_script is None:
        record = {
            "module": freeze.module_path,
            "statement": statement_name,
            "frozen_block_sha256": freeze.block_sha256,
            "engine": "none",
            "status": "NO_ENGINE_CONFIGURED",
            "pins": pins,
        }
        append_ledger(ledger_path, record)
        return record

    candidate = run_engine(
        engine_script,
        {
            "module": freeze.module_path,
            "statement": statement_name,
            "frozen_block": freeze.block_bytes.decode("utf-8"),
        },
        timeout_s,
    )

    if re.search(r"\bnative_decide\b", candidate):
        record = {
            "module": freeze.module_path,
            "statement": statement_name,
            "frozen_block_sha256": freeze.block_sha256,
            "engine": str(engine_script),
            "status": "REJECTED",
            "reason": "candidate uses native_decide",
            "pins": pins,
        }
        append_ledger(ledger_path, record)
        return record

    frozen_head = _statement_head(freeze.block_bytes.decode("utf-8"))
    candidate_head = _statement_head(candidate)
    if candidate_head != frozen_head:
        record = {
            "module": freeze.module_path,
            "statement": statement_name,
            "frozen_block_sha256": freeze.block_sha256,
            "engine": str(engine_script),
            "status": "REJECTED",
            "reason": "statement drift: candidate statement head differs from the frozen statement",
            "statement_head_sha256": hashlib.sha256(candidate_head.encode("utf-8")).hexdigest(),
            "pins": pins,
        }
        append_ledger(ledger_path, record)
        return record

    original = module.read_text(encoding="utf-8")
    patched = original.replace(freeze.block_bytes.decode("utf-8"), candidate, 1)
    post_freeze = freeze_statement(module, statement_name)  # re-freeze from source for the diff
    if candidate not in patched:
        record = {
            "module": freeze.module_path,
            "statement": statement_name,
            "frozen_block_sha256": freeze.block_sha256,
            "engine": str(engine_script),
            "status": "REJECTED",
            "reason": "candidate block does not replace the frozen statement block exactly",
            "pins": pins,
        }
        append_ledger(ledger_path, record)
        return record

    with tempfile.TemporaryDirectory(prefix="lutar_repair_") as tmp:
        workdir = Path(tmp)
        # isolated copy: candidate elaborates in the temp tree, never the source
        candidate_module = workdir / module.name
        candidate_module.write_text(patched, encoding="utf-8")
        result = elaborate_candidate(elaborator_cmd, workdir, timeout_s)

    diff = "\n".join(
        difflib.unified_diff(
            post_freeze.block_bytes.decode("utf-8").splitlines(),
            candidate.splitlines(),
            fromfile="frozen_statement",
            tofile="candidate",
            lineterm="",
        )
    )
    if not result["elaborated"]:
        record = {
            "module": freeze.module_path,
            "statement": statement_name,
            "frozen_block_sha256": freeze.block_sha256,
            "engine": str(engine_script),
            "status": "REJECTED",
            "reason": result["reason"],
            "diff": diff,
            "pins": pins,
        }
        append_ledger(ledger_path, record)
        return record

    unexpected = [a for a in result["axioms"] if a not in TRUST_BASE]
    if unexpected:
        record = {
            "module": freeze.module_path,
            "statement": statement_name,
            "frozen_block_sha256": freeze.block_sha256,
            "engine": str(engine_script),
            "status": "REJECTED",
            "reason": f"axiom report has non-allowlisted axioms: {unexpected}",
            "diff": diff,
            "pins": pins,
        }
        append_ledger(ledger_path, record)
        return record

    record = {
        "module": freeze.module_path,
        "statement": statement_name,
        "frozen_block_sha256": freeze.block_sha256,
        "engine": str(engine_script),
        "status": "ACCEPTED_CANDIDATE_UNTRUSTED",
        "axioms_reported": result["axioms"],
        "diff": diff,
        "pins": pins,
        "note": "accepted by the sandbox contract only; NOT a repo theorem until owner-reviewed Lean CI passes",
    }
    append_ledger(ledger_path, record)
    return record


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-path", default=".")
    parser.add_argument("--module", required=True, help="module path relative to repo root")
    parser.add_argument("--statement", required=True, help="declaration name to freeze")
    parser.add_argument("--engine-script", default=None, help="UNTRUSTED engine script; omit = refuse (exit 3)")
    parser.add_argument(
        "--elaborator",
        default=None,
        help="elaboration command; default refuses to accept anything without one",
    )
    parser.add_argument("--ledger", default="repair_attempts.jsonl")
    parser.add_argument("--timeout", type=int, default=600)
    args = parser.parse_args(argv)

    root = Path(args.repo_path)
    module = root / args.module
    if not module.is_file():
        print(f"CONFIG_ERROR: module not found: {module}", file=sys.stderr)
        return 2

    elaborator_cmd: List[str] = args.elaborator.split() if args.elaborator else []
    if args.engine_script and not elaborator_cmd:
        print("CONFIG_ERROR: an engine is configured but no elaborator command is", file=sys.stderr)
        return 2

    try:
        record = run_attempt(
            root,
            module,
            args.statement,
            Path(args.engine_script) if args.engine_script else None,
            elaborator_cmd,
            Path(args.ledger),
            args.timeout,
        )
    except SandboxError as exc:
        print(f"CONFIG_ERROR: {exc}", file=sys.stderr)
        return 2

    print(json.dumps(record, indent=1, sort_keys=True))
    if record["status"] == "NO_ENGINE_CONFIGURED":
        return 3
    if record["status"] == "REJECTED":
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
