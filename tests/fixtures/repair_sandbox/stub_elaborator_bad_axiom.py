"""Stub elaborator that exits 0 but reports a non-allowlisted axiom (must be rejected)."""
import json
import sys

print(json.dumps({"axioms": ["propext", "sorryAx"]}))
sys.exit(0)
