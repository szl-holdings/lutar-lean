/-
Copyright 2026 Stephen P. Lutar Jr. (SZL Holdings).
Released under the Apache-2.0 License.

# Bracket - Classical Kauffman Bracket Skeleton

**Status: FRONTIER SCAFFOLD - NOT imported by `Lutar.lean`, NOT in
`lake build`.** It is machine-checked standalone (see the PR receipts)
and appears in the REPORT-ONLY `lean-uncompiled-census`.

Absorption of the work reported as the first knot-theory formalization
in any proof assistant [Prathamesh, "Formalising Knot Theory in
Isabelle/HOL", ITP 2015, DOI 10.1007/978-3-319-22102-1_29] (tangles as
planar "walls", tangle-move relations combined into a link equivalence,
framed links, and the Kauffman bracket with proved invariance) into the
estate's Lean 4 frontier. Lean 4 + Mathlib has no classical knot theory
today, so this module is a deliberately honest first step, not a port:
the definitions are real and machine-checked, and the witnesses, the
canonical-form theory, and the disjoint-circle rule are PROVED. The
module is SORRY-FREE as of LAP 63.

LAP 62 update: the canonical-form theory (`canonicalize`,
`canonicalize_sound`) and the R1 positive-kink relation
(`bracket_kink_R1`, restated over the canonical form) are PROVED; the
tracked-sorry baseline ratcheted DOWN 55 -> 52.

LAP 63 update: the disjoint-circle rule is PROVED in evaluation form
(`bracket_addCircle_eval`): for diagrams whose smoothings all have at
least one loop, the bracket of the diagram plus a free circle EVALUATES
to delta's value times the bracket's value, whenever `ainv` is the true
multiplicative inverse of `a`. The LAP 61 raw bag statement
`bracket (addCircle D) = pmul delta (bracket D)` was NOT honest in the
monomial-bag representation (multiplication permutes the bag) and is
DELETED, not kept; the tracked-sorry baseline ratchets DOWN 52 -> 51
and the module becomes SORRY-FREE. The evaluation form carries the
honest side condition `a * ainv = 1`: without it, `A^e * A^(-e)` could
evaluate away from 1 and the interchange argument would be false.

This module is the classical-Kauffman counterpart of
`Lutar.Knot.ReidemeisterConjecture` (the audit-Reidemeister analogue of
the same three moves on execution graphs). The two modules share no
definitions.

## What is proved here

1. `bracket_unknot`: the 0-crossing, one-loop diagram has bracket `one`
   (the Kauffman normalization: bracket of the unknot is 1).
2. `bracket_disjoint_circles`: the 0-crossing, (n+1)-loop diagram has
   bracket `dpow n delta` (the disjoint-circle rule at zero crossings:
   n+1 split circles evaluate to delta^n).
3. `bracket_degenerate`: a diagram whose loop oracle returns zero for
   every state has bracket `[]` (the zero polynomial), the declared
   degenerate convention of `term`.
4. `canonicalize` + `canonicalize_sound` (LAP 62): the canonical form
   of the monomial-bag representation (strictly ascending exponents,
   like exponents collected, zero coefficients dropped) and its
   evaluation soundness `evalSLP (canonicalize p) = evalSLP p`, proved
   from `evalSLP_padd` (evaluation is additive over the bag append) and
   `cinsert_sound` (one sorted insert preserves the evaluation).
5. `bracket_kink_R1` (LAP 62): the positive-kink relation on the
   unknot, restated honestly over the canonical form:
   `canonicalize (bracket kinkedKnot) = mono 3 (-1)`, i.e. the bracket
   of the positively kinked unknot is -A^3. The raw bag evaluates to
   [(3,-1), (-1,-1), (-1,1)]; its canonical form collects the two
   A^(-1) monomials and they cancel. PROVED by pure kernel computation.
6. Small algebra lemmas: `padd_nil_right`, `dpow_succ`, `eval_one`,
   `evalMono_zero`, `evalMono_combine`, `evalSLP_padd`, `cinsert_sound`.
   The A-exponent identity for the empty state (`tally [] = 0`) is
   encoded structurally in `term`.
7. `bracket_addCircle_eval` (LAP 63): the disjoint-circle rule in
   evaluation form: for `D` with at least one loop in every smoothing,
   `evalSLP (bracket (addCircle D)) a ainv = evalSLP delta a ainv *
   evalSLP (bracket D) a ainv` under the honest side condition
   `a * ainv = 1`. Built from `evalMono_mul` (monomial multiplication
   is evaluation-multiplicative, four exponent sign cases), `pmul_eval`
   and `shift_eval` (the multiplicative half of the interchange
   machinery), `evalSLP_bracket_sum` (the additive state-sum fold),
   and `term_addCircle_eval` (one free circle multiplies each state
   term by delta's value).

## Roadmap (deliberately NOT sorry tokens)

R2 bigon and R3 triangle invariance require a genuine tangle/boundary
structure (Prathamesh's "walls"); oracle faithfulness (that `loopsOf`
arises from an actual planar diagram) is the representation theorem;
writhe normalization to the Jones polynomial follows. Each is a
separate frontier lap.

## Provenance

- Prathamesh, T. V. H. (2015). Formalising Knot Theory in Isabelle/HOL.
  ITP 2015. DOI 10.1007/978-3-319-22102-1_29.
- Kauffman, L. H. (1991). Knots and Physics. World Scientific.
- Sparse-list Laurent representation absorbed from a public small-scale
  Lean Jones-polynomial normalization writeup (forkjoin wiki; not an
  estate surface).
- Compilation evidence: kernel-checked standalone with Lean 4.34.1
  (device harness). The repo toolchain is v4.35.0; this module is
  core-only (no Mathlib import), so it compiles on both toolchains.
- LAP 62: the core Int ring lemmas used by the canonical-form proofs
  (`Int.add_assoc`, `Int.add_comm`, `Int.add_left_comm`, `Int.add_mul`,
  `Int.zero_add`, `Int.add_zero`) and the decidable Int comparisons were
  verified present in Lean 4.34.1 core by an in-sandbox `#check` probe;
  the zero-coefficient monomial evaluation is closed by `omega`.
- LAP 63: the multiplicative core (`Int.mul_left_comm`,
  `Int.negSucc_eq`) was verified present in Lean 4.34.1 core by
  in-sandbox `#check` probes. `omega` treats raw `Int.ofNat` /
  `Int.negSucc` constructor terms as opaque atoms (distinct from the
  `Nat` coercions it understands), so every Nat bridge out of an `Int`
  constructor equation first restates the hypothesis in coercion form
  by a defeq type ascription, then rewrites with `Int.negSucc_eq`, and
  only then invokes `omega`; this three-step bridge was probe-checked
  before the proofs were written.
- Mathlib `LaurentPolynomial` migration is a tracked follow-up.
- RLVR tie-in: the proved lemmas here are drafted as candidate corpus
  problems for lean-rlvr-proving-ground (issue #43, propose-only).
-/

namespace Lutar.Knot

/-! ## Sparse Laurent polynomials (monomial-bag representation) -/

/-- A Laurent monomial in the indeterminate `A`. -/
structure Monomial where
  /-- Integer exponent of `A`. -/
  exp : Int
  /-- Integer coefficient. -/
  coeff : Int

/-- A Laurent polynomial in the indeterminate `A` with integer
coefficients, represented as a list (a "bag") of monomials. Like terms
are NOT collected and the empty list is the zero polynomial. Two bags
that are reorderings or splittings of each other denote the same
polynomial; the canonical-form theory is PROVED below (`canonicalize`,
`canonicalize_sound`). -/
abbrev SLP := List Monomial

/-- The constant polynomial 1 (the Kauffman normalization). -/
def one : SLP := [⟨0, 1⟩]

/-- The monomial `c * A^e`. -/
def mono (e : Int) (c : Int) : SLP := [⟨e, c⟩]

/-- delta = -A^2 - A^(-2), the value of a single closed loop. -/
def delta : SLP := [⟨2, -1⟩, ⟨-2, -1⟩]

/-- Polynomial addition: concatenation of monomial bags. -/
def padd : SLP → SLP → SLP
  | [], q => q
  | m :: rest, q => m :: padd rest q

/-- Polynomial multiplication: pairwise products of monomials. -/
def pmul : SLP → SLP → SLP
  | [], _ => []
  | m :: rest, q =>
      (q.map fun n => ⟨m.exp + n.exp, m.coeff * n.coeff⟩) ++ pmul rest q

/-- Multiplication by the monomial `A^e`: shifts every exponent. -/
def shift (e : Int) : SLP → SLP
  | [] => []
  | m :: rest => ⟨e + m.exp, m.coeff⟩ :: shift e rest

/-- `dpow n p` is `p^n` for the monomial-bag multiplication. -/
def dpow : Nat → SLP → SLP
  | 0, _ => one
  | n + 1, p => pmul (dpow n p) p

/-- Natural powers of integers (self-contained, core-only). -/
def ipow : Int → Nat → Int
  | _, 0 => 1
  | a, n + 1 => a * ipow a n

/-- Evaluation of a monomial at `a` (for nonnegative exponents) and at
`ainv` (for negative exponents); `ainv` plays the role of `A^(-1)`. -/
def evalMono (m : Monomial) (a ainv : Int) : Int :=
  match m.exp with
  | Int.ofNat n => m.coeff * ipow a n
  | Int.negSucc k => m.coeff * ipow ainv (k + 1)

/-- Evaluation of a monomial-bag polynomial at `A = a`, `A^(-1) = ainv`. -/
def evalSLP (p : SLP) (a ainv : Int) : Int :=
  p.foldr (fun m acc => evalMono m a ainv + acc) 0

/-! ## Basic algebra lemmas -/

theorem padd_nil_right (q : SLP) : padd q [] = q := by
  induction q with
  | nil => rfl
  | cons m rest ih =>
      show m :: padd rest [] = m :: rest
      rw [ih]

theorem dpow_succ (n : Nat) (p : SLP) :
    dpow (n + 1) p = pmul (dpow n p) p := rfl

theorem eval_one (a ainv : Int) : evalSLP one a ainv = 1 := rfl

/-- A zero coefficient contributes nothing (LAP 62). -/
theorem evalMono_zero (e : Int) (a ainv : Int) :
    evalMono ⟨e, 0⟩ a ainv = 0 := by
  cases e with
  | ofNat n =>
      show (0 : Int) * ipow a n = 0
      omega
  | negSucc k =>
      show (0 : Int) * ipow ainv (k + 1) = 0
      omega

/-- Evaluation is linear in the coefficient (LAP 62): distributivity of
the integer coefficient over the power value. -/
theorem evalMono_combine (e : Int) (c1 c2 : Int) (a ainv : Int) :
    evalMono ⟨e, c1⟩ a ainv + evalMono ⟨e, c2⟩ a ainv
      = evalMono ⟨e, c1 + c2⟩ a ainv := by
  cases e with
  | ofNat n =>
      show c1 * ipow a n + c2 * ipow a n = (c1 + c2) * ipow a n
      rw [Int.add_mul]
  | negSucc k =>
      show c1 * ipow ainv (k + 1) + c2 * ipow ainv (k + 1)
        = (c1 + c2) * ipow ainv (k + 1)
      rw [Int.add_mul]

/-- Evaluation is additive over the monomial-bag append (LAP 62): the
additive half of the sum/multiplication interchange machinery. -/
theorem evalSLP_padd (p q : SLP) (a ainv : Int) :
    evalSLP (padd p q) a ainv
      = evalSLP p a ainv + evalSLP q a ainv := by
  induction p with
  | nil =>
      show evalSLP q a ainv = 0 + evalSLP q a ainv
      rw [Int.zero_add]
  | cons m rest ih =>
      show evalMono m a ainv + evalSLP (padd rest q) a ainv
        = (evalMono m a ainv + evalSLP rest a ainv) + evalSLP q a ainv
      rw [ih, Int.add_assoc]

/-! ## Multiplicative structure (LAP 63) -/

/-- Swap-of-products rearrangement (LAP 63): multiplying two products
of integers pairwise. -/
theorem mul4_swap (x1 y1 x2 y2 : Int) :
    (x1 * y1) * (x2 * y2) = (x1 * x2) * (y1 * y2) := by
  rw [Int.mul_assoc x1 y1 (x2 * y2),
    ← Int.mul_assoc y1 x2 y2, Int.mul_comm y1 x2,
    Int.mul_assoc x2 y1 y2,
    ← Int.mul_assoc x1 x2 (y1 * y2)]

/-- Cancellation on the right factor (LAP 63): if `a * ainv = 1`, then
following `a` by `ainv` is the identity on every integer. -/
theorem cancel_left {a ainv : Int} (hinv : a * ainv = 1) :
    ∀ x : Int, a * (ainv * x) = x := by
  intro x
  rw [← Int.mul_assoc, hinv, Int.one_mul]

/-- The mirror cancellation (LAP 63). -/
theorem cancel_left' {a ainv : Int} (hinv : a * ainv = 1) :
    ∀ x : Int, ainv * (a * x) = x := by
  intro x
  rw [← Int.mul_assoc, Int.mul_comm ainv a, hinv, Int.one_mul]

/-- Natural-power additivity (LAP 63): `ipow` is a monoid homomorphism
from `(Nat, +)` to `(Int, *)`. -/
theorem ipow_add (a : Int) (m n : Nat) :
    ipow a (m + n) = ipow a m * ipow a n := by
  induction n with
  | zero =>
      show ipow a m = ipow a m * 1
      rw [Int.mul_one]
  | succ k ih =>
      show a * ipow a (m + k) = ipow a m * (a * ipow a k)
      rw [ih, Int.mul_left_comm a (ipow a m) (ipow a k)]

/-- Like powers cancel to 1 (LAP 63). -/
theorem cancel_pow {a ainv : Int} (hinv : a * ainv = 1) :
    ∀ j : Nat, ipow a j * ipow ainv j = 1 := by
  intro j
  induction j with
  | zero => rfl
  | succ k ih =>
      show (a * ipow a k) * (ainv * ipow ainv k) = 1
      rw [Int.mul_assoc a (ipow a k) (ainv * ipow ainv k),
          Int.mul_left_comm a (ipow a k) (ainv * ipow ainv k),
          cancel_left hinv, ih]

/-- Generalized cancellation of like powers (LAP 63). -/
theorem cancel_pow2 {a ainv : Int} (hinv : a * ainv = 1) :
    ∀ (j : Nat) (x : Int),
      ipow a j * (ipow ainv j * x) = x := by
  intro j
  induction j with
  | zero =>
      intro x
      show (1 : Int) * ((1 : Int) * x) = x
      rw [Int.one_mul, Int.one_mul]
  | succ k ih =>
      intro x
      show (a * ipow a k) * ((ainv * ipow ainv k) * x) = x
      rw [Int.mul_assoc a (ipow a k) ((ainv * ipow ainv k) * x),
          Int.mul_left_comm a (ipow a k) ((ainv * ipow ainv k) * x),
          Int.mul_assoc ainv (ipow ainv k) x,
          cancel_left hinv, ih]

/-- The mirror generalized cancellation (LAP 63). -/
theorem cancel_pow2' {a ainv : Int} (hinv : a * ainv = 1) :
    ∀ (j : Nat) (x : Int),
      ipow ainv j * (ipow a j * x) = x := by
  have h2 : ainv * a = 1 := by
    rw [Int.mul_comm]
    exact hinv
  exact cancel_pow2 h2

/-- Monomial multiplication is evaluation-multiplicative (LAP 63):
the key multiplicative soundness step, valid when `ainv` is the true
inverse of `a`. Four sign cases on the exponents; the mixed cases are
settled by the generalized cancellation lemmas and the `Int.negSucc_eq`
plus `omega` Nat bridges, never by Nat subtraction. -/
theorem evalMono_mul (a ainv : Int) (hinv : a * ainv = 1) :
    ∀ (e1 c1 e2 c2 : Int),
      evalMono ⟨e1, c1⟩ a ainv * evalMono ⟨e2, c2⟩ a ainv
        = evalMono ⟨e1 + e2, c1 * c2⟩ a ainv := by
  intro e1 c1 e2 c2
  cases e1 with
  | ofNat m =>
      cases e2 with
      | ofNat n =>
          show (c1 * ipow a m) * (c2 * ipow a n)
            = (c1 * c2) * ipow a (m + n)
          rw [ipow_add a m n, mul4_swap]
      | negSucc k =>
          cases hsum : Int.ofNat m + Int.negSucc k with
          | ofNat j =>
              show (c1 * ipow a m) * (c2 * ipow ainv (k + 1))
                = (c1 * c2) * ipow a j
              have h3 : (m : Int) + Int.negSucc k = (j : Int) := hsum
              rw [Int.negSucc_eq k] at h3
              have hm : m = j + (k + 1) := by omega
              rw [hm, ipow_add a j (k + 1), mul4_swap,
                  Int.mul_assoc (ipow a j) (ipow a (k + 1))
                    (ipow ainv (k + 1)),
                  cancel_pow hinv, Int.mul_one]
          | negSucc j =>
              show (c1 * ipow a m) * (c2 * ipow ainv (k + 1))
                = (c1 * c2) * ipow ainv (j + 1)
              have h3 : (m : Int) + Int.negSucc k = Int.negSucc j := hsum
              rw [Int.negSucc_eq k, Int.negSucc_eq j] at h3
              have hm : m + j = k := by omega
              have hk : k + 1 = m + (j + 1) := by omega
              rw [hk, ipow_add ainv m (j + 1), mul4_swap,
                  cancel_pow2 hinv]
  | negSucc k =>
      cases e2 with
      | ofNat n =>
          cases hsum : Int.negSucc k + Int.ofNat n with
          | ofNat j =>
              show (c1 * ipow ainv (k + 1)) * (c2 * ipow a n)
                = (c1 * c2) * ipow a j
              have h3 : Int.negSucc k + (n : Int) = (j : Int) := hsum
              rw [Int.negSucc_eq k] at h3
              have hn : n = j + (k + 1) := by omega
              rw [hn, ipow_add a j (k + 1), mul4_swap,
                  Int.mul_comm (ipow ainv (k + 1))
                    (ipow a j * ipow a (k + 1)),
                  Int.mul_assoc (ipow a j) (ipow a (k + 1))
                    (ipow ainv (k + 1)),
                  cancel_pow hinv, Int.mul_one]
          | negSucc j =>
              show (c1 * ipow ainv (k + 1)) * (c2 * ipow a n)
                = (c1 * c2) * ipow ainv (j + 1)
              have h3 : Int.negSucc k + (n : Int) = Int.negSucc j := hsum
              rw [Int.negSucc_eq k, Int.negSucc_eq j] at h3
              have hn : n + j = k := by omega
              have hk : k + 1 = n + (j + 1) := by omega
              rw [hk, ipow_add ainv n (j + 1), mul4_swap,
                  Int.mul_assoc (ipow ainv n) (ipow ainv (j + 1))
                    (ipow a n),
                  Int.mul_comm (ipow ainv (j + 1)) (ipow a n),
                  cancel_pow2' hinv]
      | negSucc n =>
          have h1 : k + n + 1 + 1 = (k + 1) + (n + 1) := by omega
          have hadd : ipow ainv (k + n + 1 + 1)
              = ipow ainv (k + 1) * ipow ainv (n + 1) := by
            rw [h1, ipow_add ainv (k + 1) (n + 1)]
          show (c1 * ipow ainv (k + 1))
              * (c2 * ipow ainv (n + 1))
            = (c1 * c2) * ipow ainv (k + n + 1 + 1)
          rw [mul4_swap, ← hadd]

/-- Explicit-coefficient form of `evalMono_mul` (LAP 63): the first
factor's exponent and coefficient are given as plain integers, which
keeps every downstream `rw` syntactically matched. -/
theorem evalMono_mulL (a ainv : Int) (hinv : a * ainv = 1) :
    ∀ (e c : Int) (n : Monomial),
      evalMono ⟨e, c⟩ a ainv * evalMono n a ainv
        = evalMono ⟨e + n.exp, c * n.coeff⟩ a ainv := by
  intro e c n
  cases n with
  | mk e2 c2 =>
      exact evalMono_mul a ainv hinv e c e2 c2

/-- Shifting by `e` multiplies the value by the value of `A^e` (LAP 63). -/
theorem evalMono_shift (a ainv : Int) (hinv : a * ainv = 1)
    (e : Int) (m : Monomial) :
    evalMono ⟨e + m.exp, m.coeff⟩ a ainv
      = evalMono ⟨e, 1⟩ a ainv * evalMono m a ainv := by
  have h1 : evalMono ⟨e, 1⟩ a ainv * evalMono m a ainv
      = evalMono ⟨e + m.exp, 1 * m.coeff⟩ a ainv :=
    evalMono_mulL a ainv hinv e 1 m
  rw [Int.one_mul] at h1
  rw [← h1]

/-- Fold accumulation is additive in the seed (LAP 63). -/
theorem evalSLP_acc (a ainv : Int) :
    ∀ (l : SLP) (init : Int),
      l.foldr (fun m acc => evalMono m a ainv + acc) init
        = evalSLP l a ainv + init := by
  intro l
  induction l with
  | nil =>
      intro init
      show init = 0 + init
      rw [Int.zero_add]
  | cons m rest ih =>
      intro init
      show evalMono m a ainv
          + List.foldr (fun m' acc => evalMono m' a ainv + acc) init rest
        = (evalMono m a ainv + evalSLP rest a ainv) + init
      rw [ih init,
          Int.add_assoc (evalMono m a ainv) (evalSLP rest a ainv) init]

/-- Evaluation is additive over list append (LAP 63). -/
theorem evalSLP_append (a ainv : Int) (l1 l2 : SLP) :
    evalSLP (l1 ++ l2) a ainv
      = evalSLP l1 a ainv + evalSLP l2 a ainv := by
  show List.foldr (fun m acc => evalMono m a ainv + acc) 0 (l1 ++ l2)
    = evalSLP l1 a ainv
      + List.foldr (fun m acc => evalMono m a ainv + acc) 0 l2
  rw [List.foldr_append, evalSLP_acc a ainv l1]

/-- Evaluation is multiplicative over the pairwise monomial product
(LAP 63). -/
theorem evalSLP_map_mul (a ainv : Int) (hinv : a * ainv = 1)
    (m : Monomial) :
    ∀ q : SLP,
      evalSLP (q.map fun n =>
          ⟨m.exp + n.exp, m.coeff * n.coeff⟩) a ainv
        = evalMono m a ainv * evalSLP q a ainv := by
  intro q
  induction q with
  | nil =>
      show (0 : Int) = evalMono m a ainv * 0
      omega
  | cons n rest ih =>
      have h1 : evalMono m a ainv * evalMono n a ainv
          = evalMono ⟨m.exp + n.exp, m.coeff * n.coeff⟩ a ainv :=
        evalMono_mulL a ainv hinv m.exp m.coeff n
      show evalMono ⟨m.exp + n.exp, m.coeff * n.coeff⟩ a ainv
          + evalSLP (rest.map fun n' =>
              ⟨m.exp + n'.exp, m.coeff * n'.coeff⟩) a ainv
        = evalMono m a ainv
          * (evalMono n a ainv + evalSLP rest a ainv)
      rw [← h1, ih,
          Int.mul_add (evalMono m a ainv) (evalMono n a ainv)
            (evalSLP rest a ainv)]

/-- Evaluation is multiplicative over polynomial multiplication (LAP
63): the multiplicative half of the interchange machinery. -/
theorem pmul_eval (a ainv : Int) (hinv : a * ainv = 1) :
    ∀ (p q : SLP),
      evalSLP (pmul p q) a ainv
        = evalSLP p a ainv * evalSLP q a ainv := by
  intro p
  induction p with
  | nil =>
      intro q
      show (0 : Int) = 0 * evalSLP q a ainv
      omega
  | cons m rest ih =>
      intro q
      show evalSLP ((q.map fun n =>
            ⟨m.exp + n.exp, m.coeff * n.coeff⟩)
          ++ pmul rest q) a ainv
        = (evalMono m a ainv + evalSLP rest a ainv)
          * evalSLP q a ainv
      rw [evalSLP_append, evalSLP_map_mul a ainv hinv m,
          ih q, Int.add_mul]

/-- Evaluation of an exponent shift is multiplication by the shifted
value (LAP 63). -/
theorem shift_eval (a ainv : Int) (hinv : a * ainv = 1) :
    ∀ (e : Int) (p : SLP),
      evalSLP (shift e p) a ainv
        = evalMono ⟨e, 1⟩ a ainv * evalSLP p a ainv := by
  intro e p
  induction p with
  | nil =>
      show (0 : Int) = evalMono ⟨e, 1⟩ a ainv * 0
      omega
  | cons m rest ih =>
      show evalMono ⟨e + m.exp, m.coeff⟩ a ainv
          + evalSLP (shift e rest) a ainv
        = evalMono ⟨e, 1⟩ a ainv
          * (evalMono m a ainv + evalSLP rest a ainv)
      rw [evalMono_shift a ainv hinv e m, ih,
          Int.mul_add (evalMono ⟨e, 1⟩ a ainv) (evalMono m a ainv)
            (evalSLP rest a ainv)]

/-! ## Canonical form (LAP 62: proved) -/

/-- Insert one monomial `c * A^e` into a canonical list (strictly
ascending by exponent, no duplicate exponents, no zero coefficients):
equal exponents are collected, fully cancelling results are dropped. -/
def cinsert (e c : Int) : SLP → SLP
  | [] => if c = 0 then [] else [⟨e, c⟩]
  | n :: rest =>
      if e < n.exp then
        if c = 0 then n :: rest else ⟨e, c⟩ :: n :: rest
      else if e = n.exp then
        if c + n.coeff = 0 then rest
        else Monomial.mk n.exp (c + n.coeff) :: rest
      else n :: cinsert e c rest

/-- One sorted insert preserves the evaluation (LAP 62: proved with the
core Int ring lemmas only). -/
theorem cinsert_sound (e c : Int) :
    ∀ (p : SLP) (a ainv : Int),
      evalSLP (cinsert e c p) a ainv
        = evalMono ⟨e, c⟩ a ainv + evalSLP p a ainv := by
  intro p
  induction p with
  | nil =>
      intro a ainv
      show evalSLP (if c = 0 then ([] : SLP) else [⟨e, c⟩]) a ainv
        = evalMono ⟨e, c⟩ a ainv + evalSLP ([] : SLP) a ainv
      by_cases h0 : c = 0
      · rw [if_pos h0, h0, evalMono_zero, Int.zero_add]
      · rw [if_neg h0]
        rfl
  | cons n rest ih =>
      cases n with
      | mk e' c' =>
        intro a ainv
        show evalSLP
          (if e < e' then
            if c = 0 then ⟨e', c'⟩ :: rest else ⟨e, c⟩ :: ⟨e', c'⟩ :: rest
          else if e = e' then
            if c + c' = 0 then rest
            else Monomial.mk e' (c + c') :: rest
          else ⟨e', c'⟩ :: cinsert e c rest) a ainv
          = evalMono ⟨e, c⟩ a ainv
            + (evalMono ⟨e', c'⟩ a ainv + evalSLP rest a ainv)
        by_cases hlt : e < e'
        · rw [if_pos hlt]
          by_cases h0 : c = 0
          · rw [if_pos h0, h0, evalMono_zero, Int.zero_add]
            rfl
          · rw [if_neg h0]
            rfl
        · rw [if_neg hlt]
          by_cases heq : e = e'
          · rw [if_pos heq]
            by_cases hsum : c + c' = 0
            · rw [if_pos hsum, heq, ← Int.add_assoc, evalMono_combine,
                hsum, evalMono_zero, Int.zero_add]
            · rw [if_neg hsum, heq, ← Int.add_assoc]
              show evalMono (Monomial.mk e' (c + c')) a ainv
                  + evalSLP rest a ainv
                = (evalMono ⟨e', c⟩ a ainv + evalMono ⟨e', c'⟩ a ainv)
                  + evalSLP rest a ainv
              rw [← evalMono_combine]
          · rw [if_neg heq]
            show evalMono ⟨e', c'⟩ a ainv
                + evalSLP (cinsert e c rest) a ainv
              = evalMono ⟨e, c⟩ a ainv
                + (evalMono ⟨e', c'⟩ a ainv + evalSLP rest a ainv)
            rw [ih a ainv, Int.add_left_comm]

/-- The canonical form of a monomial-bag polynomial (LAP 62): strictly
ascending exponents, like exponents collected, zero coefficients
dropped. -/
def canonicalize (p : SLP) : SLP :=
  p.foldr (fun m acc => cinsert m.exp m.coeff acc) []

/-- Evaluation soundness of canonicalization (LAP 62: proved). -/
theorem canonicalize_sound (p : SLP) (a ainv : Int) :
    evalSLP (canonicalize p) a ainv = evalSLP p a ainv := by
  induction p with
  | nil => rfl
  | cons m rest ih =>
      show evalSLP (cinsert m.exp m.coeff (canonicalize rest)) a ainv
        = evalMono ⟨m.exp, m.coeff⟩ a ainv + evalSLP rest a ainv
      rw [cinsert_sound m.exp m.coeff, ih]

/-! ## Diagram skeletons and the state-sum bracket -/

/-- A smoothing state: one Bool per crossing (`true` is the A-smoothing
and `false` is the B-smoothing). -/
abbrev State := List Bool

/-- Extend every state of an n-crossing diagram by one crossing. -/
def extendState (s : State) : List State := [s ++ [true], s ++ [false]]

/-- Self-contained list bind over states. -/
def bindL : List State → (State → List State) → List State
  | [], _ => []
  | s :: rest, f => f s ++ bindL rest f

/-- All 2^n smoothing states of a diagram with `n` crossings. -/
def allStates : Nat → List State
  | 0 => [[]]
  | n + 1 => bindL (allStates n) extendState

/-- Tally of a state: (#A-smoothings) - (#B-smoothings), the exponent
of the bracket's `A` factor. -/
def tally : State → Int
  | [] => 0
  | true :: rest => 1 + tally rest
  | false :: rest => -1 + tally rest

/-- A link diagram skeleton: a crossing count together with a loop
oracle that maps each smoothing state to the number of closed loops of
the fully smoothed diagram. The oracle abstracts the planar embedding;
that an arbitrary oracle arises from a genuine planar diagram is NOT
assumed (faithfulness is roadmap, see the module doc). -/
structure Diagram where
  /-- Number of crossings. -/
  crossings : Nat
  /-- Loops of the diagram smoothed along state `s`. Genuine diagrams
  have at least one loop in every smoothing. -/
  loopsOf : State → Nat

/-- The Kauffman bracket state-sum term of one smoothing state:
`A^(tally) * delta^(loops - 1)`. A state with zero loops contributes the
zero polynomial (declared degenerate convention; cannot occur for a
genuine diagram). The empty state has `tally [] = 0`, so its term needs
no `A`-shift; this is encoded structurally (the zero-crossing
witnesses then compute without any integer-arithmetic lemma). -/
def term (D : Diagram) (s : State) : SLP :=
  match D.loopsOf s with
  | 0 => []
  | n + 1 =>
      match s with
      | [] => dpow n delta
      | _ => shift (tally s) (dpow n delta)

/-- The Kauffman bracket polynomial of a diagram skeleton: the state
sum over all smoothings. -/
def bracket (D : Diagram) : SLP :=
  (allStates D.crossings).foldr (fun s acc => padd (term D s) acc) []

/-- The 0-crossing diagram with `n` split loops (the n-component
unlink, as seen by the loop oracle). -/
def zeroCrossing (n : Nat) : Diagram where
  crossings := 0
  loopsOf := fun _ => n

/-- Disjoint union with one free unknot: every smoothing gains exactly
one loop, and the crossing count is unchanged. -/
def addCircle (D : Diagram) : Diagram where
  crossings := D.crossings
  loopsOf := fun s => D.loopsOf s + 1

/-- The unknot with one positive kink: one crossing whose A-smoothing
yields two loops and whose B-smoothing yields one loop. -/
def kinkedKnot : Diagram where
  crossings := 1
  loopsOf := fun s =>
    match s with
    | [true] => 2
    | [false] => 1
    | _ => 0

/-- The state-sum term with the loop count given explicitly (LAP 63):
a reformulation of `term` that exposes the loop count as an ordinary
argument, so the addCircle loop count `D.loopsOf s + 1` can be rewritten
as a bare Nat without match-elaboration friction. -/
def termN (loops : Nat) (s : State) : SLP :=
  match loops with
  | 0 => []
  | n + 1 =>
      match s with
      | [] => dpow n delta
      | _ => shift (tally s) (dpow n delta)

/-- `termN` is a faithful reformulation of `term` (LAP 63). -/
theorem termN_eq (D : Diagram) (s : State) :
    term D s = termN (D.loopsOf s) s := rfl

/-- The addCircle state-sum term, with the loop count exposed (LAP 63). -/
theorem termN_addCircle (D : Diagram) (s : State) :
    term (addCircle D) s = termN (D.loopsOf s + 1) s := rfl

/-! ## Proved base witnesses -/

/-- The Kauffman normalization: the bracket of the unknot is 1. -/
theorem bracket_unknot : bracket (zeroCrossing 1) = one := rfl

/-- Disjoint-circle rule at zero crossings: the (n+1)-component
unlink evaluates to `delta^n`. -/
theorem bracket_disjoint_circles (n : Nat) :
    bracket (zeroCrossing (n + 1)) = dpow n delta := by
  show padd (term (zeroCrossing (n + 1)) []) [] = dpow n delta
  rw [padd_nil_right]
  rfl

theorem fold_padd_nil {g : State → SLP} (h : ∀ s, g s = []) :
    ∀ (l : List State), l.foldr (fun s acc => padd (g s) acc) [] = [] := by
  intro l
  induction l with
  | nil => rfl
  | cons s rest ih =>
      show padd (g s)
        (List.foldr (fun s' acc => padd (g s') acc) [] rest) = []
      rw [h s]
      exact ih

/-- The degenerate convention: a diagram with zero loops in every
smoothing has the zero polynomial as its bracket. -/
theorem bracket_degenerate (n : Nat) :
    bracket (Diagram.mk n (fun _ => 0)) = [] := by
  have h : ∀ s, term (Diagram.mk n (fun _ => 0)) s = [] := fun _ => rfl
  exact fold_padd_nil h (allStates n)

/-! ## The R1 positive-kink relation (LAP 62: proved) -/

/-- The positive-kink relation on the unknot (LAP 62: PROVED, restated
honestly over the canonical form): the bracket of the positively kinked
unknot canonicalizes to -A^3. The raw bag evaluates to
[(3, -1), (-1, -1), (-1, 1)]; the canonical form collects the two
A^(-1) monomials and they cancel. -/
theorem bracket_kink_R1 :
    canonicalize (bracket kinkedKnot) = mono 3 (-1) := by
  rfl

/-! ## The disjoint-circle rule (LAP 63: proved) -/

/-- One free circle multiplies the state term by delta's value (LAP
63): for a diagram whose smoothings all have at least one loop, the
term of the diagram plus a free circle evaluates to delta's value times
the term of the diagram. -/
theorem term_addCircle_eval (D : Diagram)
    (h : ∀ s, 1 ≤ D.loopsOf s) (a ainv : Int) (hinv : a * ainv = 1)
    (s : State) :
    evalSLP (term (addCircle D) s) a ainv
      = evalSLP delta a ainv * evalSLP (term D s) a ainv := by
  rw [termN_addCircle, termN_eq]
  cases Nat.le.dest (h s) with
  | intro k hk0 =>
    have h3 : D.loopsOf s + 1 = Nat.succ (Nat.succ k) := by omega
    have h4 : D.loopsOf s = Nat.succ k := by omega
    rw [h3, h4]
    cases s with
    | nil =>
        show evalSLP (pmul (dpow k delta) delta) a ainv
          = evalSLP delta a ainv * evalSLP (dpow k delta) a ainv
        rw [pmul_eval a ainv hinv,
            Int.mul_comm (evalSLP (dpow k delta) a ainv)
              (evalSLP delta a ainv)]
    | cons b bs =>
        show evalSLP (shift (tally (b :: bs)) (pmul (dpow k delta) delta))
            a ainv
          = evalSLP delta a ainv
            * evalSLP (shift (tally (b :: bs)) (dpow k delta)) a ainv
        rw [shift_eval a ainv hinv (tally (b :: bs))
              (pmul (dpow k delta) delta),
            pmul_eval a ainv hinv,
            shift_eval a ainv hinv (tally (b :: bs)) (dpow k delta),
            ← Int.mul_assoc
              (evalMono ⟨tally (b :: bs), 1⟩ a ainv)
              (evalSLP (dpow k delta) a ainv)
              (evalSLP delta a ainv),
            Int.mul_comm
              (evalMono ⟨tally (b :: bs), 1⟩ a ainv
                * evalSLP (dpow k delta) a ainv)
              (evalSLP delta a ainv)]

/-- The state-sum fold evaluates to the additive state sum (LAP 63). -/
theorem evalSLP_bracket_sum (a ainv : Int) (g : State → SLP) :
    ∀ l : List State,
      evalSLP (l.foldr (fun s acc => padd (g s) acc) []) a ainv
        = l.foldr (fun s acc => evalSLP (g s) a ainv + acc) 0 := by
  intro l
  induction l with
  | nil => rfl
  | cons s rest ih =>
      show evalSLP (padd (g s)
          (List.foldr (fun s' acc => padd (g s') acc) [] rest)) a ainv
        = evalSLP (g s) a ainv
          + List.foldr (fun s' acc =>
              evalSLP (g s') a ainv + acc) 0 rest
      rw [evalSLP_padd, ih]

/-- Disjoint-circle rule (LAP 63: PROVED in evaluation form): adding a
free circle to a diagram whose smoothings all have at least one loop
multiplies the bracket's VALUE by delta's value, provided `ainv` is the
true multiplicative inverse of `a`. This replaces the LAP 61 raw
bag-equality statement, which was not honest in the monomial-bag
representation (the multiplication order permutes the bag). -/
theorem bracket_addCircle_eval (D : Diagram)
    (h : ∀ s, 1 ≤ D.loopsOf s) (a ainv : Int) (hinv : a * ainv = 1) :
    evalSLP (bracket (addCircle D)) a ainv
      = evalSLP delta a ainv * evalSLP (bracket D) a ainv := by
  have hAC := term_addCircle_eval D h a ainv hinv
  have hcon : ∀ (l : List State),
      l.foldr (fun s acc =>
          evalSLP (term (addCircle D) s) a ainv + acc) 0
        = l.foldr (fun s acc =>
          evalSLP delta a ainv * evalSLP (term D s) a ainv + acc) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons s rest ih =>
        show evalSLP (term (addCircle D) s) a ainv
            + List.foldr (fun s' acc =>
                evalSLP (term (addCircle D) s') a ainv + acc) 0 rest
          = evalSLP delta a ainv * evalSLP (term D s) a ainv
            + List.foldr (fun s' acc =>
                evalSLP delta a ainv
                  * evalSLP (term D s') a ainv + acc) 0 rest
        rw [hAC s, ih]
  have hint : ∀ (l : List State),
      evalSLP delta a ainv
        * l.foldr (fun s acc => evalSLP (term D s) a ainv + acc) 0
        = l.foldr (fun s acc =>
            evalSLP delta a ainv * evalSLP (term D s) a ainv + acc) 0 := by
    intro l
    induction l with
    | nil =>
        show evalSLP delta a ainv * 0 = 0
        omega
    | cons s rest ih =>
        show evalSLP delta a ainv
            * (evalSLP (term D s) a ainv
              + List.foldr (fun s' acc =>
                  evalSLP (term D s') a ainv + acc) 0 rest)
          = evalSLP delta a ainv * evalSLP (term D s) a ainv
            + List.foldr (fun s' acc =>
                evalSLP delta a ainv
                  * evalSLP (term D s') a ainv + acc) 0 rest
        rw [Int.mul_add, ih]
  show evalSLP ((allStates (addCircle D).crossings).foldr
      (fun s acc => padd (term (addCircle D) s) acc) []) a ainv
    = evalSLP delta a ainv
      * evalSLP ((allStates (addCircle D).crossings).foldr
          (fun s acc => padd (term D s) acc) []) a ainv
  rw [evalSLP_bracket_sum a ainv (term (addCircle D))
      (allStates (addCircle D).crossings),
    evalSLP_bracket_sum a ainv (term D)
      (allStates (addCircle D).crossings),
    hcon (allStates (addCircle D).crossings),
    ← hint (allStates (addCircle D).crossings)]

end Lutar.Knot
