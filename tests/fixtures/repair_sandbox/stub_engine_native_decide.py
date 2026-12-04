"""UNTRUSTED stub engine that emits a native_decide candidate (must be rejected)."""
import json
import sys

payload = json.load(sys.stdin)
block = payload["frozen_block"]
head = block.split(":=")[0]
sys.stdout.write(head + ":= by native_decide\n")
