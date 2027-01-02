import Lake
open Lake DSL

package «lutar» where
  -- Lean 4 + Mathlib package for the Lutar Invariant uniqueness theorem.

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0"

@[default_target]
lean_lib «Lutar» where
  -- Library root: Lutar/

lean_lib «RefVectors» where
  -- Top-level module imported by MainRef; declared as its own lean_lib so
  -- `lake exe ref_vectors` can resolve `import RefVectors`.
  roots := #[`RefVectors]

@[default_target]
lean_lib «LedgerIdentities» where
  -- Additive, EXPERIMENTAL: machine-checked CHECKED/SYMBOLIC-class identities
  -- lifted from the szl-formula-ledger corpus (formulas/corpus.json). Lives
  -- OUTSIDE Lutar/ so it is NOT counted by .github/scripts/lean_numbers.py and
  -- does NOT touch the locked Doctrine-v11 baseline nor the locked-proven set
  -- {F1,F4,F7,F11,F12,F18,F19,F22}. Every theorem is sorry-free and
  -- Mathlib-lemma-backed; built (and kernel-checked) by `lake build` (default).
  roots := #[`LedgerIdentities]

@[default_target]
lean_lib «PutnamShowcase» where
  -- Putnam formalization showcase (Showcase/PutnamLean/). Mathlib-free, core
  -- Lean only; each module is honestly labeled REAL (kernel-checked, zero
  -- `sorry`) or DEMO (statement formalized, proof `sorry`). Lives outside
  -- Lutar/ so it is NOT counted by .github/scripts/lean_numbers.py and does not
  -- touch the locked Doctrine-v11 baseline. Built by `lake build` (default).
  srcDir := "Showcase/PutnamLean"
  roots := #[`P01, `P02, `P03, `P04]

@[default_target]
lean_lib «FrontierShowcase» where
  -- Celestial / infrared-triangle frontier instance (Showcase/Frontier/).
  -- Mathlib-free, core Lean only; EXPERIMENTAL, kernel-checked by `decide`
  -- (zero `sorry`). Lives outside Lutar/ so it is NOT counted by
  -- .github/scripts/lean_numbers.py and does not touch the locked Doctrine-v11
  -- baseline. Built by `lake build` (default).
  srcDir := "Showcase/Frontier"
  roots := #[`CelestialIRTriangle, `QuantumInfoWitness, `TopoInfoWitness, `RelationalMeshWitness, `EnergyBudgetWitness, `ReleaseAdmissionWitness]

@[default_target]
lean_lib «LandauerShowcase» where
  -- Landauer energy-floor frontier witness (Showcase/Frontier/). Mathlib-free,
  -- core Lean only; EXPERIMENTAL, kernel-checked (zero `sorry`). Declared as its
  -- own lean_lib (separate roots line) so it composes cleanly alongside the
  -- FrontierShowcase lib without colliding. Lives outside Lutar/ so it is NOT
  -- counted by .github/scripts/lean_numbers.py and does not touch the locked
  -- Doctrine-v11 baseline. Built by `lake build` (default).
  srcDir := "Showcase/Frontier"
  roots := #[`LandauerFloorWitness]

@[default_target]
lean_lib «AgenticBodyShowcase» where
  -- Anatomy-shell agentic-body witness (Showcase/Frontier/). Mathlib-free, core
  -- Lean only; EXPERIMENTAL, kernel-checked (zero `sorry`). Declared as its OWN
  -- lean_lib (separate roots line) so it composes cleanly alongside the other
  -- Frontier libs without colliding with the open #239/#240 branches. Lives
  -- outside Lutar/ so it is NOT counted by .github/scripts/lean_numbers.py and
  -- does not touch the locked Doctrine-v11 baseline. Built by `lake build`.
  srcDir := "Showcase/Frontier"
  roots := #[`AgenticBodyWitness]

@[default_target]
lean_lib «HarvestBudgetShowcase» where
  -- Harvest-budget bound frontier witness (Showcase/Frontier/). Mathlib-free,
  -- core Lean only; EXPERIMENTAL, kernel-checked (zero `sorry`). Declared as its
  -- own lean_lib (separate roots line) so it composes cleanly alongside the other
  -- Frontier libs without colliding. Lives outside Lutar/ so it is NOT counted by
  -- .github/scripts/lean_numbers.py and does not touch the locked Doctrine-v11
  -- baseline. Built by `lake build` (default).
  srcDir := "Showcase/Frontier"
  roots := #[`HarvestBudgetWitness]

@[default_target]
lean_lib «CredoVerdictShowcase» where
  -- Credo Agent Governor → SZL verdict witness (Showcase/Frontier/).
  -- Mathlib-free, core Lean only; EXPERIMENTAL, kernel-checked (zero `sorry`).
  -- Lives outside Lutar/ so lean_numbers.py does not count it and Conjecture 1
  -- is not touched. Built by `lake build` (default).
  srcDir := "Showcase/Frontier"
  roots := #[`CredoVerdictWitness]

-- TensorLean PTX-range absorption (Showcase/GpuKernelLean/): the explicit
-- special-register range-table pattern and the fail-closed frontend
-- principle from TensorLean (Apache-2.0, github.com/TensorLean/TensorLean,
-- arXiv:2612.05654). EXPERIMENTAL, additive; Mathlib-free, core Lean only;
-- kernel-checked, zero sorry; PATTERN ABSORPTION, not a port and not a
-- PTX semantics (no kernel-verification claim). Lives outside Lutar/ so
-- it is NOT counted by .github/scripts/lean_numbers.py and does not touch
-- the locked Doctrine-v11 baseline. Built by lake build (default).
@[default_target]
lean_lib «GpuKernelShowcase» where
  srcDir := "Showcase/GpuKernelLean"
  roots := #[`GpuKernelShowcase]

lean_exe «check» where
  root := `Main

lean_exe «ref_vectors» where
  root := `MainRef
  -- Reads reference-vectors.json (TS-generated) and asserts Λ₉ parity
  -- between the Lean-side Float implementation and the production TS
  -- runtime. CI invokes:  lake exe ref_vectors <path-to-json>

@[default_target]
lean_lib «DiscoveryWitness» where
  -- Proof-to-Discovery witness (DiscoveryWitness.lean). EXPERIMENTAL, additive;
  -- Mathlib-free, core Lean only (house precedent: FrontierShowcase libs),
  -- kernel-checked, zero `sorry`. Formalizes the a11oy
  -- Proof-to-Discovery decision logic (szl.discovery/v1): fail-closed verdicts
  -- (any non-PROVEN question forces HOLD), absence of evidence is UNRESOLVED
  -- never PROVEN, no promotion without a RECOMMENDED reward verdict, and the
  -- owner-gated witness theorem (no candidate is PROMOTION_ELIGIBLE while
  -- independently_witnessed is UNRESOLVED). Honest scope: kernel-checks the
  -- ENGINE LOGIC, not the evidence and not the witness itself (owner-gated).
  -- Lives outside Lutar/ so it is NOT counted by
  -- .github/scripts/lean_numbers.py and does not touch the locked Doctrine-v11
  -- baseline. Built by `lake build` (default).
  roots := #[`DiscoveryWitness]

@[default_target]
lean_lib «WitnessQuorumShowcase» where
  -- Core-only EXPERIMENTAL results outside the locked Lutar/ baseline.
  roots := #[`Showcase.WitnessQuorum.ReceiptHistory, `Showcase.WitnessQuorum.HonestOverlap,
             `Showcase.WitnessQuorum.BoundaryChecks]

@[default_target]
lean_lib «MindmeldInterconnect» where
  -- AI-Mindmeld (Latent Interconnect Protocol) absorption, OUROBOROS:
  -- Lean 4 + Mathlib formalization of the interp_v1 write rule
  -- (MindmeldInterconnect.lean). EXPERIMENTAL, additive; sorry-free,
  -- Mathlib-backed (house precedent: LedgerIdentities / DiscoveryWitness).
  -- Formalizes the UNCLAMPED real semantics: norm preservation under
  -- m != 0, alpha = 0 identity, h = 0 zero, delta = 0 with alpha < 1.
  -- Not affiliated with Polymathic AI; upstream cited by commit in the
  -- module header. Lives outside Lutar/ so it is NOT counted by
  -- .github/scripts/lean_numbers.py and does not touch the locked
  -- Doctrine-v11 baseline. Built by `lake build` (default).
  roots := #[`MindmeldInterconnect]

-- AIMM LIP interconnect (experimental, additive): root-level module outside
-- `Lutar/`, not counted by `lean_numbers.py`; does not touch the Doctrine-v11
-- baseline. Source: Golkar/Kovalic/Ho, AI Mindmeld: A Latent Interconnect
-- Protocol (2026), arXiv:2610.30215. Kimi advisory AIMM-ABSORB-EXEC-20261204.
@[default_target]
lean_lib «LipInterconnect» where
  roots := #[`LipInterconnect]

-- Independent, read-only audit of the paper-facing dependency sets.
-- Includes no new declarations in Lutar and no historical hash gate.
@[default_target]
lean_lib «PublicationAxiomAudit» where
  roots := #[`PublicationAxiomAudit]
