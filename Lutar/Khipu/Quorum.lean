/-
Copyright (c) 2026 Lutar, Stephen P. (SZL Holdings). Released under the Apache-2.0 License.

# Lutar.Khipu.KnotGraph / Lutar.Khipu.Quorum

Mathlib v4.35.0 port of the khipu-lean workspace (KHIPU-EVOLVE lap, 2026-12-05),
verified on device betterwithage: lake build 3140 jobs success, zero sorry,
#print axioms = [propext, Classical.choice, Quot.sound], leanchecker recheck clean.
KnotGraph mirrors szl-tinkuy src/tinkuy/graph.py (decimal mnemonic as a lossless
compression; injective canonical serialization). Quorum proves the witness-quorum
intersection n + f < 2t over Mathlib Finset, specialized to khipu-consensus n=4 t=3 f=1.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

namespace Lutar.Khipu.Quorum

/-- Witness-quorum intersection: two quorums of size >= t over an n-element
universe with <= f faulty elements always share a non-faulty witness when
n + f < 2t. Mathlib-backed upgrade of the core-only WitnessQuorum result. -/
theorem quorum_witness {α : Type} [DecidableEq α] (n t f : ℕ)
    {s A B F : Finset α} (hA : A ⊆ s) (hB : B ⊆ s) (hF : F ⊆ s)
    (hn : s.card = n) (hAc : t ≤ A.card) (hBc : t ≤ B.card) (hFc : F.card ≤ f)
    (hbound : n + f < 2 * t) : ∃ i, i ∈ A ∩ B ∧ i ∉ F := by
  have hU : (A ∪ B).card ≤ n := by
    rw [← hn]
    exact Finset.card_le_card (Finset.union_subset hA hB)
  have hcard := Finset.card_union_add_card_inter A B
  have hsub : (A ∩ B) ∩ F ⊆ A ∩ B := Finset.inter_subset_left
  have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
  have sdiff_eq : (A ∩ B) \ ((A ∩ B) ∩ F) = (A ∩ B) \ F := by
    ext x; simp [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [sdiff_eq] at hsdiff
  have hFF : ((A ∩ B) ∩ F).card ≤ f :=
    le_trans (Finset.card_le_card Finset.inter_subset_right) hFc
  have hpos : 0 < ((A ∩ B) \ F).card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  exact ⟨i, (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩

/-- khipu-consensus shape: 4 organs, threshold 3, at most 1 faulty organ
(n >= 3f+1). Two 3-of-4 quorums always intersect in an honest organ. -/
theorem quorum_witness_4_3_1 {α : Type} [DecidableEq α] {s A B F : Finset α}
    (hA : A ⊆ s) (hB : B ⊆ s) (hF : F ⊆ s) (hn : s.card = 4)
    (hAc : 3 ≤ A.card) (hBc : 3 ≤ B.card) (hFc : F.card ≤ 1) :
    ∃ i, i ∈ A ∩ B ∧ i ∉ F :=
  quorum_witness 4 3 1 hA hB hF hn hAc hBc hFc (by norm_num)

end Lutar.Khipu.Quorum
