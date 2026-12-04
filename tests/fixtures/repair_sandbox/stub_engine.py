"""UNTRUSTED stub engine for repair-sandbox tests.

Reads a JSON payload on stdin, prints a candidate proof block on stdout.
The candidate keeps the frozen statement head exactly (it must, or the
sandbox rejects it for statement drift) and replaces the proof body.
"""
import json
import sys

payload = json.load(sys.stdin)
block = payload["frozen_block"]
head = block.split(":=")[0]
sys.stdout.write(head + ":= by trivial\n")
