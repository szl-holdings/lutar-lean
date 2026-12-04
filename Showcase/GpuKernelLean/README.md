# GpuKernelLean showcase

TensorLean-pattern absorption (OUROBOROS frontier lap, 2026-12-04).

Source absorbed: **TensorLean** - the first framework to formally verify
production GPU kernels at the PTX level
(github.com/TensorLean/TensorLean, Apache-2.0; paper: *TensorLean: Formal
Verification of Production GPU Kernels*, Qiang, Yang, Rong, Gu,
arXiv:2612.05654, submitted 2026-12-03).

Patterns absorbed (`GpuKernelShowcase.lean`, REAL: kernel-checked, zero
`sorry`, Mathlib-free, core Lean only):

1. **Explicit special-register range table** (upstream
   `PtxSem/Semantics/Syntax.lean`, `SReg.range`): launch bounds as
   machine-checked data, with derived `.u32`-fitting theorems and the
   honest overflow-existence theorem for the dominant TensorLean bug class
   (32-bit integer offset overflow: the largest reported class among 72
   bugs found across FlashAttention-2/3/4, DeepGEMM and Liger).
2. **Fail-closed frontend principle** (upstream `lean/Frontend` -
   "nothing is dropped silently"): a total mnemonic lookup that refuses
   unknown registers (witnessed: `%gridid` returns `none`) instead of
   guessing.

Honest scope: **pattern absorption, not a port, not a PTX semantics**.
No instruction semantics, no symbolic happens-before machinery, no SMT
translation, and no claim about any real kernel. `SReg` covers only the
launch-geometry registers; out-of-subset registers deliberately fail the
lookup.

Outside `Lutar/`: not counted by `.github/scripts/lean_numbers.py`; does
not touch the locked Doctrine-v11 baseline. Built by `lake build`
(default).
