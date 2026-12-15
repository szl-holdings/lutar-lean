"""Thin Python wrapper around the lutar-lean repository files.

The wheel carries, as plain data files, the repository's Lean toolchain pin,
lake manifest, lakefile, Lutar.lean and the Lutar/ library sources. It does not
bundle or run the Lean compiler and does not check any proof; building the Lean
project needs Lean and the full repository (the lakefile also declares
libraries that are not part of this package).
"""
from __future__ import annotations

from pathlib import Path

__version__ = "0.1.0"
__all__ = ["__version__", "lean_dir", "lean_toolchain"]


def lean_dir() -> Path:
    """Directory holding the carried Lean files (the repository root in a checkout)."""
    here = Path(__file__).resolve().parent
    for candidate in (here / "lean", here.parents[1]):
        if (candidate / "lean-toolchain").is_file():
            return candidate
    raise FileNotFoundError("lean-toolchain is not available in this installation")


def lean_toolchain() -> str:
    """Return the pinned Lean toolchain string, e.g. 'leanprover/lean4:vX.Y.Z'."""
    return (lean_dir() / "lean-toolchain").read_text(encoding="utf-8").strip()
