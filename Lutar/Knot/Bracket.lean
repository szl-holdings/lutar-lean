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
the definitions are real and machine-checked, the witnesses and the
canonical-form theory are PROVED, and the one remaining deep obligation
is a tracked `sorry` disclosed in SORRIES.md.

LAP 62 update: the canonical-form theory (`canonicalize`,
`canonicalize_sound`) and the R1 positive-kink relation
(`bracket_kink_R1`, restated over the canonical form) are PROVED; the
tracked-sorry baseline ratchets DOWN 55 -> 52. `bracket_addCircle`
remains the single tracked obligation in this module.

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

## Tracked open obligations (each a tracked `sorry`, disclosed)

- `bracket_addCircle`: bracket(D plus a free circle) = delta * bracket(D)
  for diagrams whose states all have at least one loop; needs the
  sum/multiplication interchange over the state list.
  `evalSLP_padd` (LAP 62) is the additive half of that machinery.
- Roadmap (deliberately NOT sorry tokens): R2 bigon and R3 triangle
  invariance require a genuine tangle/boundary structure (Prathamesh's
  "walls"); oracle faithfulness (that `loopsOf` arises from an actual
  planar diagram) is the representation theorem; writhe normalization
  to the Jones polynomial follows. Each is a separate frontier lap.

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

/-! ## Tracked open obligations -/

/-- Disjoint-circle rule in full (TRACKED): adding a free circle
multiplies the bracket by delta, for diagrams with at least one loop in
every smoothing. Needs the sum/multiplication interchange over the
state list; `evalSLP_padd` (LAP 62) is the additive half of that
machinery, the multiplicative half is the LAP 63 target. -/
theorem bracket_addCircle (D : Diagram) (h : ∀ s, 1 ≤ D.loopsOf s) :
    bracket (addCircle D) = pmul delta (bracket D) :=
  sorry -- sorry_bracket_addCircle

end Lutar.Knot
