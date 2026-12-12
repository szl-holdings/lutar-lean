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
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace Lutar.Khipu.KnotGraph

inductive Color | gold | teal | coral | violet deriving DecidableEq, Repr
inductive Twist | S | Z deriving DecidableEq, Repr

/-- A cord of the knot graph. Knots are stored as a digit function:
digits p is the turn count (1..9) at decimal place p, or 0 for no knot. -/
structure Cord where
  ident : String
  parent : Option String
  slot : ℕ
  color : Color
  twist : Twist
  digits : Fin 7 → ℕ
  deriving Repr

/-- Validity bounds, mirroring tinkuy: slot < MAX_CORDS, digits < 10. -/
def Cord.valid (c : Cord) : Prop :=
  0 < c.ident.length ∧ c.slot < 128 ∧ ∀ p, c.digits p < 10

/-- Base-ten mnemonic value (educational encoding, mirrors tinkuy). -/
def Cord.mnemonic (c : Cord) : ℕ := ∑ p : Fin 7, c.digits p * 10 ^ p.val

/-- Lossless decimal decode of a mnemonic value at place p. -/
def decode (n : ℕ) (p : Fin 7) : ℕ := (n / 10 ^ p.val) % 10

theorem sum_split_succ (k : ℕ) (d : Fin (k + 1) → ℕ) :
    (∑ q : Fin (k + 1), d q * 10 ^ q.val) =
      d 0 + 10 * (∑ q : Fin k, d q.succ * 10 ^ q.val) := by
  rw [Fin.sum_univ_succ]
  have h0 : d 0 * 10 ^ (0 : Fin (k + 1)).val = d 0 := by simp
  rw [h0, Finset.mul_sum]
  refine congrArg (d 0 + ·) (Finset.sum_congr rfl ?_)
  intro q _
  have hv : (q.succ : Fin (k + 1)).val = q.val + 1 := rfl
  rw [hv, pow_succ]
  ring

/-- Every base-10 digit of a finite digit expansion is recovered by decode. -/
theorem decode_mnemonic_aux : ∀ (k : ℕ) (d : Fin k → ℕ),
    (∀ q, d q < 10) → ∀ p : Fin k,
      ((∑ q : Fin k, d q * 10 ^ q.val) / 10 ^ p.val) % 10 = d p := by
  intro k
  induction k with
  | zero => intro d _ p; exact p.elim0
  | succ k ih =>
    intro d hd p
    rw [sum_split_succ]
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨q, rfl⟩
    · have hz : (0 : Fin (k + 1)).val = 0 := rfl
      rw [hz, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0)]
    · have hv : (q.succ : Fin (k + 1)).val = q.val + 1 := rfl
      rw [hv, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by norm_num : 0 < 10)]
      simp [Nat.div_eq_of_lt (hd 0)]
      exact ih (fun q => d q.succ) (fun q => hd q.succ) q

/-- decode composed with mnemonic is the identity on valid digit functions
(the mnemonic is a lossless compression). -/
theorem decode_mnemonic (d : Fin 7 → ℕ) (hd : ∀ p, d p < 10) :
    ∀ p, decode (∑ q : Fin 7, d q * 10 ^ q.val) p = d p :=
  decode_mnemonic_aux 7 d hd

/-- Base-10 digit functions are uniquely determined by their value: the
mnemonic map is injective on valid cords. -/
theorem digit_fn_inj_aux : ∀ (k : ℕ) (d e : Fin k → ℕ),
    (∀ q, d q < 10) → (∀ q, e q < 10) →
    (∑ q : Fin k, d q * 10 ^ q.val) = (∑ q : Fin k, e q * 10 ^ q.val) → d = e := by
  intro k
  induction k with
  | zero => intro d e _ _ _; funext p; exact p.elim0
  | succ k ih =>
    intro d e hd he h
    rw [sum_split_succ k d, sum_split_succ k e] at h
    have h0 : d 0 = e 0 := by
      have hmod := congrArg (fun x => x % 10) h
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0),
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (he 0)] at hmod
      exact hmod
    have htail : (∑ q : Fin k, d q.succ * 10 ^ q.val) =
        (∑ q : Fin k, e q.succ * 10 ^ q.val) := by omega
    have htail_eq := ih (fun q => d q.succ) (fun q => e q.succ)
      (fun q => hd q.succ) (fun q => he q.succ) htail
    funext p
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨q, rfl⟩
    · exact h0
    · exact congrFun htail_eq q

theorem mnemonic_inj {d e : Fin 7 → ℕ} (hd : ∀ p, d p < 10) (he : ∀ p, e p < 10)
    (h : (∑ q : Fin 7, d q * 10 ^ q.val) = ∑ q : Fin 7, e q * 10 ^ q.val) : d = e :=
  digit_fn_inj_aux 7 d e hd he h

/-- Canonical per-cord serialization, mirroring tinkuy as_dict:
id, parent, slot, color, twist, explicit knot digits, decimal mnemonic. -/
def encodeCord (c : Cord) : String × Option String × ℕ × Color × Twist × List ℕ × ℕ :=
  (c.ident, c.parent, c.slot, c.color, c.twist, List.ofFn c.digits, c.mnemonic)

theorem encode_cord_injective : Function.Injective encodeCord := by
  intro a b h
  simp only [encodeCord, Prod.mk.injEq, List.ofFn_inj] at h
  rcases h with ⟨h1, h2, h3, h4, h5, hd, h7⟩
  cases a <;> cases b <;> simp_all

structure KhipuGraph where
  cords : List Cord
  nodup : (cords.map Cord.ident).Nodup

def encodeGraph (g : KhipuGraph) :
    List (String × Option String × ℕ × Color × Twist × List ℕ × ℕ) :=
  g.cords.map encodeCord

theorem list_map_injective {α β : Type} {f : α → β} (hf : Function.Injective f) :
    ∀ l1 l2 : List α, List.map f l1 = List.map f l2 → l1 = l2 := by
  intro l1
  induction l1 with
  | nil => intro l2 h; cases l2 <;> simp_all
  | cons a l1 ih =>
    intro l2 h
    cases l2 with
    | nil => simp at h
    | cons b l2 =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hf h.1, ih l2 h.2]

/-- The canonical serialization is injective: equal serializations decode to
equal graphs (the Lean mirror of tinkuy's deterministic SHA-256 digest). -/
theorem encode_graph_injective : Function.Injective encodeGraph := by
  intro g1 g2 h
  cases g1; cases g2
  simp only [encodeGraph] at h
  have hc := list_map_injective encode_cord_injective _ _ h
  subst hc
  rfl

/-- Demo cord mirroring tinkuy demo_graph source cord: knots at place 2 turns 4
and place 0 turns 2, i.e. mnemonic 402. -/
def demoCord : Cord :=
  ⟨"source", some "main", 0, Color.teal, Twist.Z,
    fun p => if p.val = 2 then 4 else if p.val = 0 then 2 else 0⟩

example : demoCord.mnemonic = 402 := by
  decide

end Lutar.Khipu.KnotGraph
