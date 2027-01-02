-- SPDX-License-Identifier: Apache-2.0
-- © 2027 Lutar, Stephen P. — SZL Holdings — ORCID 0009-0001-0110-4173
import Lean
import Lutar.GraphLambda
import Lutar.Lambda.AggregatorLfp
import Lutar.Uniqueness.AxiomCheck
import Lutar.Uniqueness.TheoremU
import Lutar.Wave6.GraphSubstrate
import Lutar.Wave6.InfoSubstrate
import Lutar.Wave6.MetricSpectral
import Lutar.Wave6.SubGaussianKL
import Lutar.Wave8.AxiomDisclosure

/-!
# Publication dependency audit

Run `lake build PublicationAxiomAudit` to reproduce the dependency reports
against this checkout and its toolchain. This target has no new theorems.
It checks the current declarations. It does not rerun an archived toolchain,
verify a paper's hypotheses or change the set of locked formulas.

P2 names follow the declaration inventory in szl-papers at 94e791e,
thesis/arxiv/graph-substrate/main.tex. The paper writes Lambda for Λ in
three names. It cites lutar-lean 8de25baf1d5adcc11238d13e17a9a7eaaf05af6d.
-/
open Lean Elab Command

-- Theorem U variants and the two list-length checks
#print axioms Lutar.Uniqueness.TheoremU_LambdaUnique
#print axioms Lutar.Uniqueness.TheoremU_LambdaUnique_eq
#print axioms Lutar.Wave8.AxiomDisclosure.locked_count_eight
#print axioms Lutar.Uniqueness.AxiomCheck.locked_count_eight

-- P2 inventory (25 distinct declarations)
#print axioms Lutar.GraphLambda.Λ_graph_automorphism_invariant
#print axioms Lutar.GraphLambda.Λ_graph_invariant_under_automorphism
#print axioms Lutar.GraphLambda.prod_vertexLambda_iso_invariant
#print axioms Lutar.GraphLambda.Λ_graph_iso_invariant
#print axioms Wave6.GraphSubstrate.mpRun_det
#print axioms Wave6.GraphSubstrate.gnn_le_wl
#print axioms Wave6.GraphSubstrate.step_lt
#print axioms Wave6.GraphSubstrate.iterStep_drains
#print axioms Wave6.GraphSubstrate.iterStep_empties
#print axioms Wave6.GraphSubstrate.edge_decisions_bounded
#print axioms Wave6.GraphSubstrate.adj_pred_relabel_invariant
#print axioms Wave6.GraphSubstrate.countAdj_relabel_invariant
#print axioms Wave6.InfoSubstrate.dpi_postprocess_collapse
#print axioms Wave6.InfoSubstrate.dpi_count_pullback
#print axioms Wave6.InfoSubstrate.fano_collision_forces_error
#print axioms Wave6.InfoSubstrate.coverage_conservation
#print axioms Wave6.InfoSubstrate.miscoverage_le_total
#print axioms Wave6.MetricSpectral.frechet_coord_lipschitz
#print axioms Wave6.MetricSpectral.frechet_coord_nonexpand
#print axioms Wave6.MetricSpectral.frechet_isometric_embedding
#print axioms Wave6.MetricSpectral.geometric_contraction
#print axioms Wave6.MetricSpectral.contraction_nonincrease
#print axioms Wave6.SubGaussianKL.c3_hoeffding_sum_ge_le
#print axioms Wave6.SubGaussianKL.c4_azuma_hoeffding_sum_ge_le
#print axioms Wave6.SubGaussianKL.c5_gibbs_kl_nonneg

-- The ten AggregatorLfp results
#print axioms Lutar.Lambda.AggregatorLfp.iterate_succ
#print axioms Lutar.Lambda.AggregatorLfp.iterate_mono
#print axioms Lutar.Lambda.AggregatorLfp.lfp_is_fixed
#print axioms Lutar.Lambda.AggregatorLfp.lfp_least
#print axioms Lutar.Lambda.AggregatorLfp.iterate_le_lfp
#print axioms Lutar.Lambda.AggregatorLfp.iSup_iterate_le_lfp
#print axioms Lutar.Lambda.AggregatorLfp.iterate_succ_le_map_iSup
#print axioms Lutar.Lambda.AggregatorLfp.lfp_eq_iSup_iterate_of_commute
#print axioms Lutar.Lambda.AggregatorLfp.lfp_eq_iSup_iterate
#print axioms Lutar.Lambda.AggregatorLfp.lambda_route_stable

-- Check the environment directly. Changes in source hashes or ordering of
-- printed dependencies cannot turn this check green or red.
run_cmd do
  let trusted := [``propext, ``Classical.choice, ``Quot.sound]
  let names := [
    ``Lutar.Uniqueness.TheoremU_LambdaUnique,
    ``Lutar.Uniqueness.TheoremU_LambdaUnique_eq,
    ``Lutar.Wave8.AxiomDisclosure.locked_count_eight,
    ``Lutar.Uniqueness.AxiomCheck.locked_count_eight,
    ``Lutar.GraphLambda.Λ_graph_automorphism_invariant,
    ``Lutar.GraphLambda.Λ_graph_invariant_under_automorphism,
    ``Lutar.GraphLambda.prod_vertexLambda_iso_invariant,
    ``Lutar.GraphLambda.Λ_graph_iso_invariant,
    ``Wave6.GraphSubstrate.mpRun_det,
    ``Wave6.GraphSubstrate.gnn_le_wl,
    ``Wave6.GraphSubstrate.step_lt,
    ``Wave6.GraphSubstrate.iterStep_drains,
    ``Wave6.GraphSubstrate.iterStep_empties,
    ``Wave6.GraphSubstrate.edge_decisions_bounded,
    ``Wave6.GraphSubstrate.adj_pred_relabel_invariant,
    ``Wave6.GraphSubstrate.countAdj_relabel_invariant,
    ``Wave6.InfoSubstrate.dpi_postprocess_collapse,
    ``Wave6.InfoSubstrate.dpi_count_pullback,
    ``Wave6.InfoSubstrate.fano_collision_forces_error,
    ``Wave6.InfoSubstrate.coverage_conservation,
    ``Wave6.InfoSubstrate.miscoverage_le_total,
    ``Wave6.MetricSpectral.frechet_coord_lipschitz,
    ``Wave6.MetricSpectral.frechet_coord_nonexpand,
    ``Wave6.MetricSpectral.frechet_isometric_embedding,
    ``Wave6.MetricSpectral.geometric_contraction,
    ``Wave6.MetricSpectral.contraction_nonincrease,
    ``Wave6.SubGaussianKL.c3_hoeffding_sum_ge_le,
    ``Wave6.SubGaussianKL.c4_azuma_hoeffding_sum_ge_le,
    ``Wave6.SubGaussianKL.c5_gibbs_kl_nonneg,
    ``Lutar.Lambda.AggregatorLfp.iterate_succ,
    ``Lutar.Lambda.AggregatorLfp.iterate_mono,
    ``Lutar.Lambda.AggregatorLfp.lfp_is_fixed,
    ``Lutar.Lambda.AggregatorLfp.lfp_least,
    ``Lutar.Lambda.AggregatorLfp.iterate_le_lfp,
    ``Lutar.Lambda.AggregatorLfp.iSup_iterate_le_lfp,
    ``Lutar.Lambda.AggregatorLfp.iterate_succ_le_map_iSup,
    ``Lutar.Lambda.AggregatorLfp.lfp_eq_iSup_iterate_of_commute,
    ``Lutar.Lambda.AggregatorLfp.lfp_eq_iSup_iterate,
    ``Lutar.Lambda.AggregatorLfp.lambda_route_stable]
  unless names.length == 39 && names.eraseDups.length == 39 do
    throwError "Expected 39 distinct declarations in the publication audit"
  for name in names do
    let deps ← collectAxioms name
    unless deps.toList.all (fun a => trusted.contains a) do
      throwError "Unexpected dependency of {name}: {deps}"
  logInfo "Publication axiom audit passed for 39 distinct declarations"
