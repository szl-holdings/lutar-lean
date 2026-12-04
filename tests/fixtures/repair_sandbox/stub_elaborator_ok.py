"""Stub elaborator: exits 0 and prints a machine-parsable allowlisted axiom report."""
import json
import sys

print("stub elaboration ran in isolation")
print(json.dumps({"axioms": ["propext", "Classical.choice", "Quot.sound"]}))
sys.exit(0)
