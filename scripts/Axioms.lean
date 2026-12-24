import LevyMaps
import LevyMapsSolution.Theorem11
import LevyMapsSolution.Theorem12
import LevyMapsSolution.Theorem62

/-!
Checks that the theorems of the correspondence record exist, and that they and all the other theorems of
`LevyMaps/Statements` and `LevyMapsSolution` depend only on `propext`, `Classical.choice` and `Quot.sound`.
Run `lake env lean scripts/Axioms.lean` after `lake build LevyMaps LevyMapsSolution`.
-/

open Lean Elab Command

run_cmd do
  let named : List Name := [
    `LevyMaps.labelledBridge_converges,
    `LevyMaps.labelledBridge_looptree_converges,
    `LevyMaps.pointDistCode_converges,
    `LevyMaps.jointMapLimit_theorem23,
    `LevyMaps.jointMapLimit_looptree_converges,
    `LevyMaps.brownianTwoPointIdentity,
    `LevyMaps.mapCodes_converge_brownian,
    `LevyMaps.mapCodes_converge_stable,
    `LevyMaps.corollary31,
    `LevyMaps.corollary31_conditional,
    `LevyMaps.corollary31_bridges_converge,
    `LevyMaps.looptree_ae_volume_ball_lt,
    `LevyMaps.jointMapLimit_ae_volume_ball_lt,
    `LevyMaps.looptreeDist_eq_zero_iff,
    `LevyMaps.looptreeDist_eq_zero_count,
    `LevyMaps.IsBridgeLaw.ae_looptree_ball_subset,
    `LevyMaps.RegularExcursion.looptree_ball_subset,
    `LevyMaps.spinePoisson_laplace,
    `LevyMaps.spinePoisson_ae_prepassage_le,
    `LevyMaps.IsBridgeLaw.identDistrib_looptreeBallVolumes_reflect,
    `LevyMaps.IsBridgeLaw.identDistrib_looptreeDist_reflect,
    `LevyMaps.jointMapLimit_ae_dist_eq_zero_of_looptreeDist_eq_zero,
    `LevyMaps.ae_separates_of_tendsto_jointLaw,
    `LevyMaps.separates_of_tendsto_treeCode,
    `LevyMaps.exists_separates_of_tendsto_rescaledMapLaw,
    `LevyMaps.exists_separatingPair_near,
    `LevyMaps.ae_eventually_trace_or_randomGap,
    `LevyMaps.brownian_ae_dyadic_ruin,
    `LevyMaps.looptree_ae_exists_holder,
    `LevyMaps.levy_maximal_inequality,
    `LevyMaps.levy_small_jumps_maximal_inequality,
    `LevyMaps.labels_ae_exists_holder,
    `LevyMaps.jointMapLimit_ae_exists_holder,
    `LevyMaps.levyProcesses_converge,
    `LevyMaps.jointMapLimits_converge,
    `LevyMaps.jointMapLimit_spec,
    `LevyMaps.looptree_dimensions,
    `LevyMaps.levyMap_dimensions,
    `LevyMaps.exists_subseq_tendsto_rescaledMapLaw,
    `LevyMaps.labelledLooptrees_converge,
    `LevyMaps.labelledLooptree_spec,
    `LevyMaps.Challenge.looptree_dimensions,
    `LevyMaps.Challenge12.levyMap_dimensions,
    `LevyMaps.Challenge62.labelledLooptrees_converge]
  let env ← getEnv
  for c in named do
    unless env.contains c do throwError "{c} is missing"
  let mut n := 0
  for (c, i) in env.constants.toList do
    let some m := env.getModuleIdxFor? c | continue
    let mod := env.header.moduleNames[m]!
    unless (`LevyMaps.Statements).isPrefixOf mod || (`LevyMapsSolution).isPrefixOf mod do continue
    unless (i matches .thmInfo _) && !c.isInternal do continue
    let bad := (← liftCoreM (collectAxioms c)).filter fun a =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains a
    unless bad.isEmpty do throwError "{c} depends on {bad}"
    n := n + 1
  logInfo m!"{n} theorems checked, standard axioms only"
