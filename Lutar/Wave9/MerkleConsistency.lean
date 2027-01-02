-- SPDX-License-Identifier: Apache-2.0
-- © 2027 Lutar, Stephen P. — SZL Holdings — ORCID 0009-0001-0110-4173
import Lutar.Wave9.Merkle
import Lutar.Puriq.Formulas.ProvedFormulas

/-!
# Consistency of two nonempty Merkle log heads (experimental)

The acceptance relation mirrors the recursive subproof in RFC 9162 §2.1.4.1.
Its inputs are two sizes, the entire path of hashes and two roots. It has no
access to the underlying entries. The theorem concerns any two tree openings
of those roots. It does not assume a prefix or even a canonical tree shape.

The model assumes injective, domain-separated symbolic constructors. These are
explicit hypotheses, stronger than computational collision resistance. The
result is a soundness theorem for this recursive relation. Equivalence to the
bitwise verification loop of §2.1.4.2 and wire parsing are outside its scope.

Reference https://www.rfc-editor.org/rfc/rfc9162.html#section-2.1.4
-/

namespace Lutar.Wave9.Merkle.Consistency

open MerkleTree
open Puriq.Formula.Proved

variable {V H : Type}

/-- Split at the largest power of two strictly smaller than n. -/
def Split (k n : Nat) : Prop :=
  (∃ e : Nat, k = 2 ^ e) ∧ k < n ∧ n ≤ k + k

/-- A subproof reconstructs both roots. A complete old subtree needs no
path element at the base. Otherwise the path supplies its commitment.
Left descent extends the new root only. Right descent shares a left sibling. -/
inductive Check (branch : H × H → H) :
    Bool → Nat → Nat → List H → H → H → Prop where
  | same (known : Bool) (m : Nat) (x : H) (hm : 0 < m) :
      Check branch known m m (if known then [] else [x]) x x
  | left {known : Bool} {m k n : Nat} {path : List H} {a b : H}
      (split : Split k n) (side : m ≤ k)
      (sub : Check branch known m k path a b) (r : H) :
      Check branch known m n (path ++ [r]) a (branch (b, r))
  | right {known : Bool} {m k n : Nat} {path : List H} {a b : H}
      (split : Split k n) (side : k < m) (lt : m < n)
      (sub : Check branch false (m - k) (n - k) path a b) (l : H) :
      Check branch known m n (path ++ [l]) (branch (l, a)) (branch (l, b))

def Accepts (branch : H × H → H) (m n : Nat) (path : List H) (a b : H) : Prop :=
  0 < m ∧ m < n ∧ Check branch true m n path a b

def entries : MerkleTree V → List V
  | .leaf v => [v]
  | .node l r => entries l ++ entries r

section Soundness

variable (leafHash : V → H) (branch : H × H → H)
    (hl : Inj leafHash) (hb : Inj branch)
    (sep : ∀ v l r, leafHash v ≠ branch (l, r))

include hb sep in
private theorem open_branch {t : MerkleTree V} {a b : H}
    (ht : root leafHash branch t = branch (a, b)) :
    ∃ l r : MerkleTree V, t = .node l r ∧
      root leafHash branch l = a ∧ root leafHash branch r = b := by
  cases t with
  | leaf v => exact (sep v a b ht).elim
  | node l r =>
    have hp : (root leafHash branch l, root leafHash branch r) = (a, b) := hb ht
    exact ⟨l, r, rfl, (Prod.ext_iff.mp hp).1, (Prod.ext_iff.mp hp).2⟩

include hl hb sep

private theorem subproof_prefix {known : Bool} {m n : Nat} {path : List H} {a b : H}
    (ok : Check branch known m n path a b) :
    ∀ old new : MerkleTree V, root leafHash branch old = a →
      root leafHash branch new = b →
      ∃ tail, entries new = entries old ++ tail := by
  have bind := merkle_root_binding leafHash branch hl hb
    (fun v l r => sep v (root leafHash branch l) (root leafHash branch r))
  induction ok with
  | same known m x hm =>
    intro old new ho hn
    exact ⟨[], by rw [bind old new (ho.trans hn.symm), List.append_nil]⟩
  | left split side sub sibling ih =>
    intro old new ho hn
    obtain ⟨l, r, rfl, hleft, _⟩ := open_branch leafHash branch hb sep hn
    obtain ⟨tail, ht⟩ := ih old l ho hleft
    exact ⟨tail ++ entries r, by rw [entries, ht, List.append_assoc]⟩
  | right split side lt sub sibling ih =>
    intro old new ho hn
    obtain ⟨l, r, rfl, hleft, hright⟩ := open_branch leafHash branch hb sep ho
    obtain ⟨u, v, rfl, hu, hv⟩ := open_branch leafHash branch hb sep hn
    obtain ⟨tail, ht⟩ := ih r v hright hv
    have sameLeft := bind l u (hleft.trans hu.symm)
    exact ⟨tail, by rw [entries, entries, sameLeft, ht, List.append_assoc]⟩

/-- A verified extension preserves every earlier entry in order. -/
theorem consistency_implies_prefix (old new : MerkleTree V) (path : List H)
    (ok : Accepts branch (entries old).length (entries new).length path
      (root leafHash branch old) (root leafHash branch new)) :
    ∃ tail, entries new = entries old ++ tail :=
  subproof_prefix leafHash branch hl hb sep ok.2.2 old new rfl rfl

end Soundness

/-- Project an entry list onto F22 positions and the F4 DAG that links
each position to every earlier position. This is a model of the append
history, separate from the hash tree itself. -/
def links (n : Nat) : KhipuEdges :=
  (f22_seqLog n).map fun i => (n, i)

def edges : Nat → KhipuEdges
  | 0 => []
  | n + 1 => edges n ++ links n

def project (xs : List V) : List Nat × KhipuEdges :=
  (f22_seqLog xs.length, edges xs.length)

private theorem backward (n : Nat) : KhipuBackwardInvariant (edges n) := by
  induction n with
  | zero => simp [edges, KhipuBackwardInvariant]
  | succ n ih =>
    rw [edges]
    apply f4_khipu_append_preserves_invariant _ ih n
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    exact ⟨rfl, f22_emit_strictly_greater n i hi⟩

private theorem extend_models (n k : Nat) :
    (∃ s, f22_seqLog (n + k) = f22_seqLog n ++ s) ∧
    (∃ es, edges (n + k) = edges n ++ es) := by
  induction k with
  | zero => exact ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩
  | succ k ih =>
    obtain ⟨⟨s, hs⟩, ⟨es, he⟩⟩ := ih
    constructor
    · exact ⟨s ++ [n + k], by rw [Nat.add_succ, f22_emit_appends_length, hs,
        List.append_assoc]⟩
    · exact ⟨es ++ links (n + k), by rw [Nat.add_succ, edges, he, List.append_assoc]⟩

/-- A log extension projects to an extension of both lists. The new F4
edge list has no cycles. -/
theorem refine_f4_f22 (xs ys : List V) (h : ∃ tail, ys = xs ++ tail) :
    (∃ s, (project ys).1 = (project xs).1 ++ s) ∧
    (∃ es, (project ys).2 = (project xs).2 ++ es) ∧
    (∀ i, ¬ KhipuReach (project ys).2 i i) := by
  obtain ⟨tail, rfl⟩ := h
  unfold project
  simp only [List.length_append]
  have hext := extend_models xs.length tail.length
  exact ⟨hext.1, hext.2, f4_khipu_no_cycle _ (backward _)⟩

/-- The three nonempty consistency examples of RFC 9162 §2.1.5.
The symbols c, d and j denote leaf commitments and g and i are two-leaf
commitments. The result holds for arbitrary choices of the seven leaf hashes. -/
theorem seven_leaf_vectors (branch : H × H → H) (a b c d e f j : H) :
    let g := branch (a, b)
    let h := branch (c, d)
    let i := branch (e, f)
    let k := branch (g, h)
    let l := branch (i, j)
    let head := branch (k, l)
    Accepts branch 3 7 [c, d, g, l] (branch (g, c)) head ∧
    Accepts branch 4 7 [l] k head ∧
    Accepts branch 6 7 [i, j, k] (branch (k, i)) head := by
  let g := branch (a, b)
  let i := branch (e, f)
  let k := branch (g, branch (c, d))
  let l := branch (i, j)
  have s47 : Split 4 7 := ⟨⟨2, rfl⟩, by decide, by decide⟩
  have s24 : Split 2 4 := ⟨⟨1, rfl⟩, by decide, by decide⟩
  have s12 : Split 1 2 := ⟨⟨0, rfl⟩, by decide, by decide⟩
  have s23 : Split 2 3 := ⟨⟨1, rfl⟩, by decide, by decide⟩
  have cd : Check branch false 1 2 [c, d] c (branch (c, d)) :=
    Check.left s12 (by decide : 1 ≤ 1) (Check.same false 1 c (by decide)) d
  have cdg : Check branch true 3 4 [c, d, g] (branch (g, c)) k :=
    Check.right s24 (by decide : 2 < 3) (by decide) cd g
  have ij : Check branch false 2 3 [i, j] i l :=
    Check.left s23 (by decide : 2 ≤ 2) (Check.same false 2 i (by decide)) j
  exact ⟨⟨by decide, by decide, Check.left s47 (by decide : 3 ≤ 4) cdg l⟩,
    ⟨by decide, by decide, Check.left s47 (by decide : 4 ≤ 4)
      (Check.same true 4 k (by decide)) l⟩,
    ⟨by decide, by decide, Check.right s47 (by decide : 4 < 6) (by decide) ij k⟩⟩

#print axioms consistency_implies_prefix
#print axioms refine_f4_f22
#print axioms seven_leaf_vectors

end Lutar.Wave9.Merkle.Consistency
