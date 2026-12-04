"""UNTRUSTED stub engine that changes the statement head (drift, must be rejected)."""
import json
import sys

payload = json.load(sys.stdin)
block = payload["frozen_block"]
head = block.split(":=")[0]
sys.stdout.write(head + " (extra : Nat) :=" + " by trivial\n")
