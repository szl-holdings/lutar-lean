"""Smoke test for the thin Python package (src/lutar_lean)."""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

import lutar_lean  # noqa: E402


def test_version_matches_pyproject():
    text = (ROOT / "pyproject.toml").read_text(encoding="utf-8")
    declared = re.search(r'^version = "([^"]+)"', text, re.M).group(1)
    assert lutar_lean.__version__ == declared


def test_toolchain_pin_is_readable():
    assert lutar_lean.lean_toolchain().startswith("leanprover/lean4:")
