"""Stub elaborator that fails elaboration (nonzero exit, must be rejected)."""
import sys

print("elaboration error: unsolved goals", file=sys.stderr)
sys.exit(1)
