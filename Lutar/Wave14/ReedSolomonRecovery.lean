-- SPDX-License-Identifier: Apache-2.0
-- © 2027 Lutar, Stephen P. — SZL Holdings — ORCID 0009-0001-0110-4173
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Fintype.Card
import Lutar.Puriq.Formulas.ProvedFormulas

/-!
# Evaluation-form Reed–Solomon erasure recovery (experimental)

A shard at index i is the value of a polynomial at the node for i. The receiver
knows which indices survived and their evaluation points. Its input may
contain arbitrary placeholders elsewhere. Only surviving values are read.

This extends the scope of the arithmetic in F18 without altering that claim.
It covers erasures over any field and assumes uncorrupted survivors. It
does not certify a byte encoding, a concrete codec or correction of errors.
-/

namespace Lutar.Wave14

variable {F : Type*} [Field F] {n k : ℕ}

/-- Arbitrary data on exactly k distinct nodes admit exactly one polynomial
of degree below k. The witness is the Lagrange interpolant. -/
theorem rs_unique_from_k (points values : Fin n → F) (chosen : Finset (Fin n))
    (hsize : chosen.card = k) (hdistinct : Set.InjOn points chosen) :
    ∃! p : Polynomial F, p.degree < (k : WithBot ℕ) ∧
        ∀ i ∈ chosen, p.eval (points i) = values i := by
  subst k
  refine ⟨Lagrange.interpolate chosen points values, ?_, ?_⟩
  · exact ⟨Lagrange.degree_interpolate_lt values hdistinct,
      fun _ hi => Lagrange.eval_interpolate_at_node values hdistinct hi⟩
  · intro q hq
    exact Lagrange.eq_interpolate_of_eval_eq values hdistinct hq.1 hq.2

/-- When at least k shards survive, a choice of k is possible and every
such choice reconstructs the original message polynomial. -/
theorem rs_recover_any_k (points values : Fin n → F) (alive : Finset (Fin n))
    (henough : k ≤ alive.card) (hdistinct : Set.InjOn points alive)
    (p : Polynomial F) (hp : p.degree < (k : WithBot ℕ))
    (hdata : ∀ i ∈ alive, p.eval (points i) = values i) :
    (∃ s ⊆ alive, s.card = k) ∧
    ∀ s : Finset (Fin n), s ⊆ alive → s.card = k → Lagrange.interpolate s points values = p := by
  refine ⟨Finset.exists_subset_card_eq henough, ?_⟩
  intro s hs hsize
  have hinj : Set.InjOn points s := hdistinct.mono (fun _ hi => hs hi)
  have hdeg : p.degree < (s.card : WithBot ℕ) := by rwa [hsize]
  exact (Lagrange.eq_interpolate_of_eval_eq values hinj hdeg (fun i hi => hdata i (hs hi))).symm

/-- F18 gives the survivor count. Interpolation turns that count into
recovery from any six surviving positions of RS(10, 6). -/
theorem rs10_6_recover (points values : Fin 10 → F) (erased : Finset (Fin 10))
    (herased : erased.card ≤ 4) (hdistinct : Function.Injective points)
    (p : Polynomial F) (hp : p.degree < ((6 : ℕ) : WithBot ℕ))
    (hdata : ∀ i ∈ erasedᶜ, p.eval (points i) = values i) :
    (∃ s ⊆ erasedᶜ, s.card = 6) ∧
    ∀ s : Finset (Fin 10), s ⊆ erasedᶜ → s.card = 6 → Lagrange.interpolate s points values = p := by
  have henough : 6 ≤ erasedᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    exact Puriq.Formula.Proved.f18_erasure_tolerance erased.card herased
  exact rs_recover_any_k points values erasedᶜ henough hdistinct.injOn p hp hdata

#print axioms rs_unique_from_k
#print axioms rs_recover_any_k
#print axioms rs10_6_recover

end Lutar.Wave14
