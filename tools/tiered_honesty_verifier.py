#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# (c) 2026 Lutar, Stephen P. - SZL Holdings - ORCID 0009-0001-0110-4173
"""Text-level tiered honesty inventory for the lutar-lean corpus (absorb move 1).

Walks every .lean module under the repo's Lean source roots, classifies each
module against the default lake build targets parsed from lakefile.lean, counts
`sorry` occurrences and `axiom` declarations textually, records `native_decide`
usage, and binds the result into one deterministic inventory receipt together
with the pinned toolchain and the Mathlib revision from lake-manifest.json.

CLAIM GUARD (binding): SCOPE IS TEXT_LEVEL_INVENTORY_NO_KERNEL_REPLAY.
This tool does NOT elaborate, type-check, or kernel-check anything. It cannot
prove a module sorry-free or axiom-free; a module it reports clean may still
fail to build, and a module it reports sorry-bearing may compile fine (for
example a `sorry` inside a string or comment). Kernel truth for the locked-8
surface stays with the lake-build Locked-8 axiom guard; per-module kernel
status for unbuilt modules stays with the lean-uncompiled census. This tool
COMPLEMENTS those gates by making the full text-level corpus shape one
click-readable, deterministic artifact.

Determinism: the receipt contains no timestamps and no environment-dependent
values, so the same tree always yields byte-identical output.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any, Dict, List

SCOPE_LABEL = "TEXT_LEVEL_INVENTORY_NO_KERNEL_REPLAY"
_SORRY_RE = re.compile(r"\bsorry\b")
_AXIOM_RE = re.compile(r"^\s*axiom\s+([A-Za-z_][A-Za-z0-9_'.]*)", re.MULTILINE)
_NATIVE_DECIDE_RE = re.compile(r"\bnative_decide\b")
_IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z_][A-Za-z0-9_.]*)", re.MULTILINE)


def _read(path: Path) -> str:
    return path.read_text(encoding="utf-8", errors="replace")


def parse_lakefile_defaults(lakefile_text: str) -> List[Dict[str, Any]]:
    """Return the default-target libraries as [{'lib': name, 'srcdir': str, 'roots': [...]}].

    Text-level parse. The single @-default-targeted `Lutar` lib is treated as
    the built corpus root; other default-target libs (Showcase etc.) are
    reported separately. If the parse finds nothing, the caller must fail
    closed rather than assume an empty build.
    """
    libs: List[Dict[str, Any]] = []
    blocks = re.split(r"(?=@\[default_target\])", lakefile_text)
    for block in blocks:
        name_m = re.search(r"lean_lib\s+«([^»]+)»", block)
        if not name_m:
            continue
        lib = {"lib": name_m.group(1), "srcdir": ".", "roots": []}
        src_m = re.search(r'srcDir\s*:=\s*"([^"]+)"', block)
        if src_m:
            lib["srcdir"] = src_m.group(1)
        roots_m = re.search(r"roots\s*:=\s*#\[(.*?)\]", block, re.DOTALL)
        if roots_m:
            lib["roots"] = re.findall(r"`([A-Za-z_][A-Za-z0-9_.]*)", roots_m.group(1))
        libs.append(lib)
    return libs


def classify_module(path: Path, root: Path, default_libs: List[Dict[str, Any]]) -> Dict[str, Any]:
    text = _read(path)
    rel = path.relative_to(root).as_posix()
    sorry_lines = [i for i, line in enumerate(text.splitlines(), 1) if _SORRY_RE.search(line)]
    axiom_names = [m.group(1) for m in _AXIOM_RE.finditer(text)]
    native_decide = bool(_NATIVE_DECIDE_RE.search(text))
    imports = _IMPORT_RE.findall(text)
    in_default = False
    for lib in default_libs:
        srcdir = str(lib["srcdir"]).rstrip("/")
        if srcdir != ".":
            if rel.startswith(srcdir + "/"):
                in_default = True
                break
        else:
            # srcdir "." + root `Name`: the library root is the `Name` namespace,
            # so only Name.lean and Name/** are inferred members
            root_name = str(lib["lib"])
            if rel == root_name + ".lean" or rel.startswith(root_name + "/"):
                in_default = True
                break
    return {
        "path": rel,
        "in_default_build_inferred": in_default,
        "build_membership_evidence": "INFERRED_FROM_LAKEFILE_TEXT_NOT_OBSERVED",
        "line_count": len(text.splitlines()),
        "sorry_line_numbers": sorry_lines,
        "sorry_count_textual": len(sorry_lines),
        "axiom_declarations_textual": axiom_names,
        "native_decide_used_textual": native_decide,
        "imports": imports,
        "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
    }


def build_inventory(root: Path, source_globs: List[str]) -> Dict[str, Any]:
    lakefile = root / "lakefile.lean"
    toolchain_file = root / "lean-toolchain"
    manifest_file = root / "lake-manifest.json"
    for required in (lakefile, toolchain_file, manifest_file):
        if not required.is_file():
            raise ValueError(f"missing required file: {required}")

    toolchain = _read(toolchain_file).strip()
    default_libs = parse_lakefile_defaults(_read(lakefile))
    if not default_libs:
        raise ValueError("no default-target lean_lib parsed from lakefile.lean; refusing to assume")

    manifest = json.loads(_read(manifest_file))
    mathlib_rev = None
    for pkg in manifest.get("packages", []):
        if pkg.get("name") == "mathlib":
            mathlib_rev = pkg.get("rev")
            break
    if not mathlib_rev:
        raise ValueError("mathlib package not found in lake-manifest.json")

    modules: List[Dict[str, Any]] = []
    for pattern in source_globs:
        for path in sorted(root.glob(pattern)):
            if path.is_file():
                modules.append(classify_module(path, root, default_libs))

    in_build = [m for m in modules if m["in_default_build_inferred"]]
    outside = [m for m in modules if not m["in_default_build_inferred"]]
    receipt = {
        "schema": "szl.lutar.tiered-honesty-inventory/v1",
        "scope": SCOPE_LABEL,
        "repository": "szl-holdings/lutar-lean",
        "lean_toolchain": toolchain,
        "mathlib_rev": mathlib_rev,
        "input_hashes": {
            "lakefile_lean_sha256": hashlib.sha256(_read(lakefile).encode("utf-8")).hexdigest(),
            "lake_manifest_sha256": hashlib.sha256(_read(manifest_file).encode("utf-8")).hexdigest(),
            "lean_toolchain_sha256": hashlib.sha256(toolchain.encode("utf-8")).hexdigest(),
        },
        "detection_limits": {
            "sorry_detection": "TEXTUAL_LINE_MATCH_NON_EXHAUSTIVE: a sorry inside a string or "
            "comment can false-positive; multi-line comment sorries can be missed; generated "
            "code outside the source globs is out of scope entirely",
            "build_membership": "INFERRED_FROM_LAKEFILE_TEXT_NOT_OBSERVED: no lake build was "
            "run; observed per-module build status is the lean-uncompiled census's contract, "
            "not this one",
        },
        "default_targets_inferred": default_libs,
        "module_count": len(modules),
        "in_default_build_inferred_count": len(in_build),
        "outside_default_build_inferred_count": len(outside),
        "sorry_bearing_modules": [
            {"path": m["path"], "sorry_count_textual": m["sorry_count_textual"]}
            for m in modules
            if m["sorry_count_textual"]
        ],
        "axiom_declaring_modules": [
            {"path": m["path"], "axiom_declarations_textual": m["axiom_declarations_textual"]}
            for m in modules
            if m["axiom_declarations_textual"]
        ],
        "native_decide_modules": [m["path"] for m in modules if m["native_decide_used_textual"]],
        "exclusions": {
            "note": "every module matching the source globs is inventoried; the approximation "
            "is the inferred default-build membership, not the module set",
        },
        "claim_guard": (
            "TEXT-LEVEL ONLY: this inventory proves nothing at the Lean kernel. "
            "Kernel truth: lake-build Locked-8 guard (Tier 1) and lean-uncompiled census (per-module)."
        ),
        "modules": modules,
    }
    return receipt


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-path", default=".")
    parser.add_argument(
        "--source-glob",
        action="append",
        default=None,
        help="glob relative to repo root (repeatable); default: Lutar/**/*.lean Main.lean Showcase/**/*.lean",
    )
    parser.add_argument("--out", default=None, help="write receipt JSON here (stdout if omitted)")
    parser.add_argument("--repo-sha", default=None, help="commit sha to bind into the receipt, if known")
    args = parser.parse_args(argv)

    globs = args.source_glob or ["Lutar/**/*.lean", "Main.lean", "Showcase/**/*.lean"]
    try:
        receipt = build_inventory(Path(args.repo_path), globs)
    except ValueError as exc:
        print(f"INVENTORY_FAIL_CLOSED: {exc}", file=sys.stderr)
        return 1
    if args.repo_sha:
        receipt["repo_sha"] = args.repo_sha
    blob = json.dumps(receipt, indent=1, sort_keys=True)
    if args.out:
        Path(args.out).write_text(blob + "\n", encoding="utf-8")
        print(f"wrote {args.out}: {receipt['module_count']} modules, scope {SCOPE_LABEL}")
    else:
        print(blob)
    return 0


if __name__ == "__main__":
    sys.exit(main())
