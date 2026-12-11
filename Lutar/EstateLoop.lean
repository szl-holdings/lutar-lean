/-!
Lutar.EstateLoop v1: the estate lap loop as a verified workflow model.
Absorbs Lean4Agent (arXiv 2606.06523) into estate math: the loop
order -> council GO -> gates -> act -> receipt -> ledger is modeled so
that (1) three-authority governance composition is fail-closed,
(2) the ledger covenant "no receipt, no entry" holds by construction,
and (3) RED verdicts localize to the exact failing step.
Propose-only artifact of the OPS22C-EVOLVE lap. Core Lean 4 only,
no Mathlib import; builds standalone (receipts in the PR).
Integration import into Lutar.lean is deliberately deferred to avoid
conflicting with open sibling PR #419 (zero-stomp doctrine).
-/
namespace Lutar.EstateLoop

/-- The three estate authorities (governance-composition spec v1):
delegated authorization, owner-signed constitution, site action contract. -/
inductive Authority where
  | ownerGo | ruleset | kimiGo
deriving Repr

/-- An authority's state: missing evidence, explicit GO, explicit deny. -/
inductive AuthorityState where
  | missing | go | deny
deriving DecidableEq, Repr

/-- Conservative composition verdict. -/
inductive Verdict where
  | permit | deny | hold
deriving DecidableEq, Repr

/-- Conservative three-authority composition: PERMIT only if all three
GO; any explicit deny wins (DENY); otherwise missing evidence holds
(HOLD). Fail-closed: never PERMIT on missing or denied evidence. -/
def compose (a b c : AuthorityState) : Verdict :=
  match a, b, c with
  | .go, .go, .go => .permit
  | .deny, _, _ => .deny
  | _, .deny, _ => .deny
  | _, _, .deny => .deny
  | _, _, _ => .hold

theorem permit_only_all_go (a b c : AuthorityState)
    (h : compose a b c = Verdict.permit) :
    a = .go ∧ b = .go ∧ c = .go := by
  cases a <;> cases b <;> cases c <;> simp [compose] at h ⊢

theorem all_go_permits {a b c : AuthorityState}
    (ha : a = .go) (hb : b = .go) (hc : c = .go) :
    compose a b c = Verdict.permit := by rw [ha, hb, hc]; rfl

theorem missing_evidence_never_permits (b c : AuthorityState) :
    compose AuthorityState.missing b c ≠ Verdict.permit := by
  cases b <;> cases c <;> simp [compose]

/-- The steps of one estate lap. -/
inductive Step where
  | order | council | gates | act | receipt | ledger
deriving DecidableEq, Repr

/-- Outcome of a lap: green, or RED carrying the failing step
(trajectory localization per Lean4Agent). -/
inductive Outcome where
  | green
  | red (s : Step)
deriving Repr

/-- A RED verdict localizes to exactly the failing step. -/
def localize (o : Outcome) : Option Step :=
  match o with
  | .green => none
  | .red s => some s

theorem red_localizes (s : Step) : localize (Outcome.red s) = some s := rfl

theorem green_never_localizes : localize Outcome.green = none := rfl

/-- A ledger entry binds an action to its receipt sha (none = absent). -/
structure LedgerEntry where
  action : String
  receipt : Option String
deriving Repr

def receipted (e : LedgerEntry) : Prop := e.receipt.isSome = true

/-- Well-formed ledger: every entry carries a receipt. -/
inductive WellFormed : List LedgerEntry → Prop where
  | nil : WellFormed []
  | cons : receipted e → WellFormed es → WellFormed (e :: es)

/-- The ledger covenant: every entry in a well-formed ledger traces to
a receipt. No receipt, no entry. -/
theorem ledger_covenant (es : List LedgerEntry) (h : WellFormed es) :
    ∀ e ∈ es, receipted e := by
  induction h with
  | nil => intro e he; cases he
  | cons he _ ih =>
      intro e' he'
      cases he' with
      | head => exact he
      | tail _ ht => exact ih e' ht

/-- A PERMIT mints a ledger entry only when a receipt exists; the
caller's action identity is preserved in the minted entry (codex P2
review finding: distinct actions must not collapse to one constant
ledger record). -/
def entryFor (action : String) (v : Verdict) (receipt : Option String) : Option LedgerEntry :=
  match v with
  | .permit =>
      match receipt with
      | some r => some { action := action, receipt := some r }
      | none => none
  | _ => none

theorem no_receipt_no_entry (action : String) :
    entryFor action Verdict.permit none = none := rfl

theorem permit_entries_are_receipted (action : String) (r : String) :
    (entryFor action Verdict.permit (some r)).map receipted = some True := by
  simp [entryFor, receipted]

theorem permit_preserves_action (action : String) (r : String) :
    (entryFor action Verdict.permit (some r)).map LedgerEntry.action = some action := by
  simp [entryFor]

/-- A DENY or HOLD mints no entry at all. Generalized over the verdict
with an explicit non-permit premise (codex P2 review finding: the
previous deny-only form could not establish the documented HOLD
coverage). -/
theorem non_permit_mints_nothing (action : String) (v : Verdict) (r : Option String)
    (hv : v ≠ Verdict.permit) :
    entryFor action v r = none := by
  cases v with
  | permit => exact absurd rfl hv
  | deny => simp [entryFor]
  | hold => simp [entryFor]

/-- Composition corollary: an explicit first-authority DENY never mints. -/
theorem deny_compose_mints_nothing (action : String) (b c : AuthorityState)
    (r : Option String) :
    entryFor action (compose .deny b c) r = none := by
  have hv : compose .deny b c ≠ Verdict.permit := by
    cases b <;> cases c <;> simp [compose]
  exact non_permit_mints_nothing action _ r hv

end Lutar.EstateLoop
