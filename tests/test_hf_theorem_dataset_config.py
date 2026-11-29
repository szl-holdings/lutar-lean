"""Offline source/preservation contract, not hosted dataset or Lean proof qualification.

The original imported, selector-free card documented in huggingface/README.md
had SHA-256 d2dd80b55d719bb6768472076dad7243b4ad4c933faeff1d3270acfa77d8151f.
The current binding includes the reviewed thesis citation correction relative
to source edb8d2b918be9ad64499739b15185bb7b436107d. Other changes require review.
"""
import hashlib
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
CARD = ROOT / 'huggingface/datasets/lean-theorem-tree/README.md'
REVIEWED_BODY_SHA256 = '9cf1f454b02e6c65e074db4881367c9e4ca30bee8966aaf04cce5ff06a9d057b'
SELECTOR = (
    b'configs:\n- config_name: default\n  data_files:\n'
    b'  - split: train\n    path: data/lean_theorem_tree.json\n'
    b'  field: declarations\n'
)


def require_reviewed_card(raw):
    # Git may materialize CRLF on Windows. Only that checkout equivalence is allowed.
    # Immutable provider/source fingerprints are verified separately against raw bytes.
    raw = raw.replace(b'\r\n', b'\n')
    if not raw.startswith(b'---\n') or raw.count(SELECTOR) != 1:
        raise ValueError('exact dataset selector missing or duplicated')
    front, separator, _ = raw.partition(b'\n---\n')
    if not separator or SELECTOR.rstrip(b'\n') not in front:
        raise ValueError('selector must be inside the first YAML front matter')
    restored = raw.replace(SELECTOR, b'', 1)
    if hashlib.sha256(restored).hexdigest() != REVIEWED_BODY_SHA256:
        raise ValueError('non-configuration card bytes changed')


class DatasetConfigContract(unittest.TestCase):
    def setUp(self):
        self.raw = CARD.read_bytes()

    def test_checked_in_card_passes(self):
        require_reviewed_card(self.raw)

    def test_windows_crlf_checkout_is_equivalent(self):
        require_reviewed_card(self.raw.replace(b'\n', b'\r\n'))

    def test_single_citation_change_is_rejected(self):
        correct = b'10.5281/zenodo.19944926'
        self.assertIn(correct, self.raw)
        with self.assertRaises(ValueError):
            require_reviewed_card(self.raw.replace(correct, b'unverified identifier', 1))

    def test_original_card_is_rejected(self):
        with self.assertRaises(ValueError):
            require_reviewed_card(self.raw.replace(SELECTOR, b'', 1))

    def test_management_receipt_as_training_data_is_rejected(self):
        with self.assertRaises(ValueError):
            require_reviewed_card(self.raw.replace(b'path: data/lean_theorem_tree.json', b'path: SZL_ESTATE_MANAGED.json', 1))

    def test_wrong_json_field_is_rejected(self):
        with self.assertRaises(ValueError):
            require_reviewed_card(self.raw.replace(b'field: declarations', b'field: meta', 1))

    def test_duplicate_selector_is_rejected(self):
        with self.assertRaises(ValueError):
            require_reviewed_card(self.raw.replace(SELECTOR, SELECTOR + SELECTOR, 1))

    def test_selector_in_markdown_instead_of_yaml_is_rejected(self):
        moved = self.raw.replace(SELECTOR, b'', 1) + b'\n' + SELECTOR
        with self.assertRaises(ValueError):
            require_reviewed_card(moved)

    def test_unrelated_prose_or_badge_change_is_rejected(self):
        with self.assertRaises(ValueError):
            require_reviewed_card(self.raw + b'\nUnqualified live claim.\n')


if __name__ == '__main__':
    unittest.main()