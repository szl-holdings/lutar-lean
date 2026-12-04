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
the definitions are real and machine-checked, the base witnesses are
PROVED, and every deep obligation is a tracked `sorry` disclosed in
SORRIES.md (baseline 51 -> 55, Materials-wave precedent).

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
4. Small algebra lemmas the invariance program will need:
   `padd_nil_right`, `dpow_succ`, `eval_one`. The A-exponent identity
   for the empty state (`tally [] = 0`) is encoded structurally in
   `term` (no shift applied), which is what makes the zero-crossing
   witnesses reduce.

## Tracked open obligations (each a tracked `sorry`, disclosed)

- `canonicalize` and `canonicalize_sound`: collecting like exponents
  and dropping zero coefficients in the monomial-bag representation,
  with evaluation soundness. Required before any witness that cancels
  terms (e.g. the R1 kink relation).
- `bracket_kink_R1`: the positive-kink relation on the unknot. Honest
  hand computation: bracket(kinkedKnot) = A*delta + A^(-1)
  = A*(-A^2 - A^(-2)) + A^(-1) = -A^3 - A^(-1) + A^(-1) = -A^3.
  The monomial-bag representation cannot state the cancellation without
  `canonicalize`, so the proof is tracked.
- `bracket_addCircle`: bracket(D plus a free circle) = delta * bracket(D)
  for diagrams whose states all have at least one loop; needs the
  sum/multiplication interchange over the state list.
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
- Mathlib `LaurentPolynomial` migration is a tracked follow-up.
- RLVR tie-in: base lemmas here are drafted as candidate corpus
  problems for lean-rlvr-proving-ground (proposed separately,
  propose-only).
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
polynomial; the canonical-form theory is a tracked obligation
(`canonicalize`). -/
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

/-! ## Tracked open obligations -/

/-- Canonical form (TRACKED SORRY): collect like exponents, sort, drop
zero coefficients. -/
def canonicalize (p : SLP) : SLP :=
  sorry -- sorry_bracket_canonicalize

/-- Evaluation soundness of canonicalization (TRACKED SORRY). -/
theorem canonicalize_sound (p : SLP) (a ainv : Int) :
    evalSLP (canonicalize p) a ainv = evalSLP p a ainv :=
  sorry -- sorry_bracket_canonicalize_sound

/-- R1 positive-kink relation on the unknot (TRACKED SORRY):
bracket(kinkedKnot) = -A^3. Hand computation in the module doc; the
monomial-bag cancellation needs `canonicalize`. -/
theorem bracket_kink_R1 : bracket kinkedKnot = mono 3 (-1) :=
  sorry -- sorry_bracket_kink_R1

/-- Disjoint-circle rule in full (TRACKED SORRY): adding a free circle
multiplies the bracket by delta, for diagrams with at least one loop in
every smoothing. Needs the sum/multiplication interchange over the
state list. -/
theorem bracket_addCircle (D : Diagram) (h : ∀ s, 1 ≤ D.loopsOf s) :
    bracket (addCircle D) = pmul delta (bracket D) :=
  sorry -- sorry_bracket_addCircle

end Lutar.Knot
