/-
  GpuKernelShowcase.lean
  TensorLean-pattern absorption (OUROBOROS frontier lap, 2026-12-04).

  Source absorbed: TensorLean - the first framework formally verifying
  production GPU kernels at the PTX level (github.com/TensorLean/TensorLean,
  Apache-2.0; paper: "TensorLean: Formal Verification of Production GPU
  Kernels", Wei Qiang, Ganxiang Yang, Yi Rong, Ronghui Gu, arXiv:2612.05654).
  Two patterns are absorbed here:

  1. The explicit special-register RANGE TABLE (upstream:
     lean/PtxSem/Semantics/Syntax.lean, SReg.range): every PTX special
     register carries a machine-checked launch bound, so the dominant bug
     class in TensorLean's harvest (32-bit integer offset overflow past
     2^31, the largest reported class among 72 bugs found across
     FlashAttention-2/3/4, DeepGEMM and Liger) is discharged by arithmetic
     instead of assumed away.

  2. The fail-closed frontend principle (upstream: lean/Frontend - "nothing
     is dropped silently"): an unrecognized mnemonic is an explicit error,
     never a silent skip.

  HONEST SCOPE. This module is a PATTERN ABSORPTION, not a port and not a
  PTX semantics: it carries no instruction semantics, no symbolic
  happens-before machinery, no SMT translation, and proves nothing about
  any real kernel. SReg covers only the launch-geometry registers; genuine
  special registers outside the subset (e.g. %gridid) deliberately fail
  the lookup, which the frontend-fail-closed theorem witnesses. Bounds
  mirror the PTX ISA special-register ranges and CUDA launch limits as
  encoded upstream (CTA of at most 1024 threads, z-extent at most 64, grid
  extents 2^31 - 1 along x and 65535 along y/z, warp of 32 lanes).

  REAL: kernel-checked, zero sorry, Mathlib-free, core Lean only
  (house precedent: PutnamShowcase / FrontierShowcase libs).
-/

/-!
# PTX special-register ranges: TensorLean-pattern absorption
-/

namespace GpuKernel

/-- PTX launch-geometry special registers (subset; see module docstring). -/
inductive SReg : Type
  | laneid
  | tidX | tidY | tidZ
  | ntidX | ntidY | ntidZ
  | ctaidX | ctaidY | ctaidZ
  | nctaidX | nctaidY | nctaidZ
  deriving DecidableEq, Repr

/-- Explicit launch range [lo, hi) per special register: the range-table
pattern absorbed from TensorLean PtxSem/Semantics/Syntax.lean. The table
itself is data, checked once, and every downstream bound inherits from it. -/
def SReg.range : SReg → Nat × Nat
  | .laneid              => (0, 32)         -- warp lanes
  | .tidX | .tidY        => (0, 1024)       -- CTA threads per axis (x, y)
  | .tidZ                => (0, 64)          -- z-extent limit
  | .ntidX | .ntidY      => (1, 1025)        -- CTA size per axis, >= 1 thread
  | .ntidZ               => (1, 65)
  | .ctaidX              => (0, 2147483647)  -- grid x-extent: 2^31 - 1
  | .ctaidY | .ctaidZ    => (0, 65535)       -- grid y/z-extent
  | .nctaidX             => (1, 2147483648)  -- grid x-extent >= 1: 2^31
  | .nctaidY | .nctaidZ  => (1, 65536)

/-- Every table entry is a well-formed range. -/
theorem SReg.range_lo_le_hi (s : SReg) :
    (SReg.range s).1 ≤ (SReg.range s).2 := by
  cases s <;> decide

/-- Every table ceiling is bounded by 2^32, so it fits a PTX .u32 / .b32
register field. -/
theorem SReg.range_fits_u32 (s : SReg) :
    (SReg.range s).2 ≤ 4294967296 := by
  cases s <;> decide

/-- Hence every in-range value fits .u32 exactly. -/
theorem SReg.inrange_fits_u32 (s : SReg) (v : Nat)
    (h : v < (SReg.range s).2) : v ≤ 4294967295 := by
  have h2 := SReg.range_fits_u32 s
  omega

/-- The overflow bug class exists even inside the table: two values, each
strictly in range for a single 32-bit register, whose product blows past
2^32. This is the arithmetic fact behind the dominant TensorLean bug class
(ctaid * nctaid-style index products overflowing 32-bit byte offsets),
stated as an honest existence theorem: kernel index arithmetic must be
verified, not assumed safe because each factor fits a register. -/
theorem SReg.exists_inrange_product_overflow_u32 :
    ∃ c e : Nat,
      c < (SReg.range SReg.ctaidX).2 ∧
      e < (SReg.range SReg.nctaidX).2 ∧
      4294967296 ≤ c * e := by
  refine ⟨2147483646, 2147483647, by decide, by decide, by decide⟩

/-- Two closed witnesses of the table, for readability downstream. -/
theorem SReg.range_laneid : SReg.range SReg.laneid = (0, 32) := rfl
theorem SReg.range_ctaidX : SReg.range SReg.ctaidX = (0, 2147483647) := rfl

/-! ## Fail-closed frontend pattern -/

/-- Canonical PTX mnemonic for each special register. -/
def SReg.mnemonic : SReg → String
  | .laneid => "%laneid"
  | .tidX => "%tid.x" | .tidY => "%tid.y" | .tidZ => "%tid.z"
  | .ntidX => "%ntid.x" | .ntidY => "%ntid.y" | .ntidZ => "%ntid.z"
  | .ctaidX => "%ctaid.x" | .ctaidY => "%ctaid.y" | .ctaidZ => "%ctaid.z"
  | .nctaidX => "%nctaid.x" | .nctaidY => "%nctaid.y" | .nctaidZ => "%nctaid.z"

/-- Total, fail-closed mnemonic lookup: TensorLean's frontend principle
("nothing is dropped silently") - an unrecognized mnemonic yields none and
the caller must handle it; it is never silently skipped. -/
def SReg.ofMnemonic : String → Option SReg
  | "%laneid" => some .laneid
  | "%tid.x" => some .tidX | "%tid.y" => some .tidY | "%tid.z" => some .tidZ
  | "%ntid.x" => some .ntidX | "%ntid.y" => some .ntidY | "%ntid.z" => some .ntidZ
  | "%ctaid.x" => some .ctaidX | "%ctaid.y" => some .ctaidY | "%ctaid.z" => some .ctaidZ
  | "%nctaid.x" => some .nctaidX | "%nctaid.y" => some .nctaidY | "%nctaid.z" => some .nctaidZ
  | _ => none

/-- Known mnemonics round-trip through the fail-closed lookup. -/
theorem SReg.ofMnemonic_mnemonic (s : SReg) :
    SReg.ofMnemonic (SReg.mnemonic s) = some s := by
  cases s <;> rfl

/-- Fail-closed behavior, witnessed: %gridid is a genuine PTX special
register outside this subset, and the lookup refuses it instead of
guessing. -/
theorem SReg.ofMnemonic_gridid_none : SReg.ofMnemonic "%gridid" = none := rfl

end GpuKernel
