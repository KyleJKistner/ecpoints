import Lean
import Lean.Util.CollectAxioms

open Lean

/-- Audit selected dependencies in the actual declaration graph. This
supplements the full kernel replay, which checks every project theorem. -/
def checkRoute (env : Environment) (root : Name) (expected : List Name) : IO Unit := do
  unless (env.find? root).isSome do throw (IO.userError s!"Missing root {root}")
  let (_, result) := ((CollectAxioms.collect root).run env).run {}
  IO.println s!"{root} depends transitively on"
  for n in expected do
    unless result.visited.contains n && (env.find? n).isSome do
      throw (IO.userError s!"Dependency missing for {root} at {n}")
    IO.println s!"  {n}"
  for n in result.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throw (IO.userError s!"Unexpected dependency {n}")
  IO.println s!"  Axioms {result.axioms}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Selmer }] {} 0
  let family := [
    `Selmer.SwitchRing.binary_family,
    `Selmer.MixedTrace.Data.Input.common_matrix,
    `Selmer.MixedModel.Data.exists_realization,
    `Selmer.FibreQuotient.Data.selmer,
    `Selmer.QuotientKernel.equiv,
    `Selmer.KummerPreimage.Ordinary.comparisons,
    `Selmer.KummerPreimage.Tower.preimage,
    `Selmer.FibreQuotient.Data.dual,
    `Selmer.AllPlaces.Cover.dual]
  let frobenius := [
    `Selmer.SwitchRing.signed_action,
    `Selmer.SwitchRing.prefix_signed,
    `Selmer.ActionSwitch.Sources.Origin.endpoint_of_descent,
    `Selmer.ActionSwitch.Sources.Origin.identify_of_descent,
    `Selmer.MixedModel.Data.Realizes.switch_endpoint,
    `Selmer.MixedModel.Data.Realizes.joined_added,
    `Selmer.ActionSwitch.Sources.target]
  checkRoute env `Selmer.SwitchRing.binary_frobenius (family ++ frobenius)
  checkRoute env `Selmer.SwitchRing.frobenius_of_realization frobenius
  checkRoute env `Selmer.SwitchRing.Frame.Arithmetic.Augment.orbit_total [
    `Selmer.SwitchRing.Frame.Arithmetic.orbitIndex_action,
    `Selmer.SwitchRing.Frame.Arithmetic.orbitIndex_inverse,
    `Selmer.SwitchRing.Frame.Arithmetic.Augment.coordinate_total,
    `Selmer.SwitchRing.Frame.Arithmetic.point_total]
  checkRoute env `Selmer.SwitchRing.Frame.Arithmetic.orbit_sign [
    `Selmer.SwitchRing.Frame.Arithmetic.Augment.decode_twist,
    `Selmer.SwitchRing.Frame.Arithmetic.orbitIndex_inverse,
    `Selmer.SwitchRing.Frame.Arithmetic.Augment.coordinate,
    `Selmer.SwitchRing.Frame.Arithmetic.tupleModel]
  checkRoute env `Selmer.SwitchRing.Frame.Arithmetic.norm_family [
    `Selmer.SwitchRing.Frame.Arithmetic.transport,
    `Selmer.SwitchRing.Frame.Arithmetic.Augment.orbit_total,
    `Selmer.SwitchRing.Frame.Arithmetic.presentations_of_columns,
    `Selmer.SwitchRing.Frame.Arithmetic.signed_family,
    `Selmer.SwitchRing.Frame.Arithmetic.Augment.signed_columns,
    `Selmer.SwitchRing.Frame.Arithmetic.induced_agree,
    `Selmer.SwitchRing.Frame.Arithmetic.scalar_forced,
    `Selmer.SwitchRing.Frame.Arithmetic.Augment.first_columns,
    `Selmer.SwitchRing.Frame.Arithmetic.Augment.factor_apply,
    `Selmer.SwitchRing.Frame.Arithmetic.TateData.first_basis,
    `Selmer.SwitchRing.Frame.Arithmetic.TateData.WeilLevels.integral,
    `Selmer.SwitchRing.Frame.Arithmetic.TateData.WeilLevels.lc_multiplier,
    `Selmer.SwitchRing.Frame.Arithmetic.TateData.WeilLevels.unit_pair,
    `Selmer.SwitchRing.Frame.Arithmetic.TateData.WeilLevels.unit_value,
    `Selmer.SwitchRing.Frame.Arithmetic.TateData.domain,
    `Selmer.SwitchRing.Frame.Arithmetic.TateData.star_fixed,
    `Selmer.SwitchRing.Frame.Arithmetic.TateData.coefficient,
    `Selmer.SwitchRing.Frame.Arithmetic.TateData.approx_limit,
    `Selmer.SwitchRing.Frame.Arithmetic.TateData.multiplier_reduce,
    `Selmer.SwitchRing.Frame.Arithmetic.TateData.multiplier_lc,
    `Selmer.SwitchRing.Frame.Arithmetic.Augment.coordinate_total,
    `Selmer.SwitchRing.Frame.Arithmetic.point_total,
    `Selmer.SwitchRing.Frame.Arithmetic.point_switch,
    `Selmer.SwitchRing.Frame.Arithmetic.tupleModel,
    `Selmer.SwitchRing.Frame.Arithmetic.tuple_relations,
    `Selmer.SwitchRing.Frame.Arithmetic.graph_lift,
    `Selmer.SwitchRing.Frame.Arithmetic.graph_division,
    `Selmer.SwitchRing.Frame.Arithmetic.rotation_factor,
    `Selmer.SwitchRing.Frame.Arithmetic.universal_zero,
    `Selmer.SwitchRing.Frame.weil_determinant,
    `Selmer.SwitchRing.Frame.canonical_family,
    `Selmer.MixedTrace.Data.Input.common_matrix,
    `Selmer.AllPlaces.Cover.dual]
  checkRoute env `Selmer.Line.Poisson.Series.atom [
    `Selmer.Line.Poisson.Series.canonical,
    `Selmer.Line.Poisson.Distribution.unique,
    `Selmer.Line.Poisson.Series.distribution,
    `Selmer.Line.Poisson.Series.norm,
    `Selmer.Line.Poisson.Series.cutoff,
    `Selmer.Line.Poisson.Series.bound,
    `Selmer.Line.Poisson.Series.halve,
    `Selmer.Line.Poisson.Series.term_factorial]
  checkRoute env `Selmer.Line.Record.level_quadratic [
    `Selmer.Line.Record.relative_quadratic,
    `Selmer.Line.Record.test_odd,
    `Selmer.Line.Plane.additive_powers]
  checkRoute env `Selmer.SwitchRing.Frame.Arithmetic.signed_family [
    `Selmer.SwitchRing.Frame.Arithmetic.of_columns,
    `Selmer.SwitchRing.Frame.weil_frame,
    `Selmer.SwitchRing.Frame.weil_determinant,
    `Selmer.SwitchRing.Frame.adapted_frame,
    `Selmer.SwitchRing.Frame.twisted_columns,
    `Selmer.SwitchRing.Frame.Arithmetic.compare,
    `Selmer.SwitchRing.Frame.Arithmetic.universal_total,
    `Selmer.SwitchRing.Frame.Arithmetic.divisible_total,
    `Selmer.SwitchRing.Frame.Arithmetic.integral_total,
    `Selmer.SwitchRing.Frame.Arithmetic.residual_total,
    `Selmer.SwitchRing.Frame.canonical_family,
    `Selmer.ArithInv.Matches.normalize,
    `Selmer.MixedTrace.Data.Input.normalized_ofLocal,
    `Selmer.MixedTrace.Data.Input.common_matrix,
    `Selmer.AllPlaces.Cover.dual]
  checkRoute env `Selmer.SwitchRing.Frame.Arithmetic.prefix_total [
    `Selmer.SwitchRing.prefix_signed]
  checkRoute env `Selmer.Line.poisson_bound [
    `Selmer.Line.Process.fixed_estimates,
    `Selmer.Line.Record.fixed_quadratic,
    `Selmer.Line.Record.quadratic,
    `Selmer.Line.Record.continuous,
    `Selmer.Line.Record.degree,
    `Selmer.Line.Record.unramified,
    `Selmer.Line.Process.specific_estimates,
    `Selmer.Line.Process.actual_escape,
    `Selmer.Line.retained_bound,
    `Selmer.Line.Diagram.euler_of_places,
    `Selmer.Line.Descent.dimension,
    `Selmer.Line.LocalProfile.shift_bound,
    `Selmer.Line.PrimeTable.tested,
    `Selmer.Line.Plane.probability,
    `Selmer.Line.Global.lift,
    `Selmer.Line.Poisson.Independent.transfer,
    `Selmer.Line.Poisson.Independent.smooth,
    `Selmer.Line.Poisson.Distribution.translate,
    `Selmer.Line.Poisson.Weights.shift,
    `Selmer.Line.Poisson.Weights.adjacent,
    `Selmer.Line.Poisson.Weights.step_bound]
  checkRoute env `Selmer.Line.stratified [
    `Selmer.Line.slice_error,
    `Selmer.Line.Poisson.Independent.average,
    `Selmer.Line.Process.relative_estimates,
    `Selmer.Line.Record.level_quadratic,
    `Selmer.Line.Poisson.Weights.step_bound,
    `Selmer.Line.retained_bound,
    `Selmer.Line.Process.actual_escape,
    `Selmer.Line.Descent.dimension]
  checkRoute env `Selmer.ArithInv.Spans.exact [
    `Selmer.ArithInv.Spans.kernel,
    `Selmer.ArithInv.sum_local]
  checkRoute env `Selmer.ArithInv.Spans.canonical [
    `Selmer.ArithInv.Spans.lower,
    `Selmer.ArithInv.trace_at_class]
  checkRoute env `Selmer.ArithInv.Spans.canonical_support [
    `Selmer.ArithInv.Spans.lower_support]
  checkRoute env `Selmer.SwitchRing.Frame.canonical_family [
    `Selmer.SwitchRing.Frame.from_generator,
    `Selmer.ArithInv.LocalRoots.surjective,
    `Selmer.ArithInv.Roots.lift_cycle,
    `Selmer.HilbertScalar.primitive,
    `Selmer.ArithInv.affine_finite,
    `Selmer.ArithInv.affine_open,
    `Selmer.ArithInv.Control.spans_at,
    `Selmer.ArithInv.Spans.data_eq,
    `Selmer.ArithInv.Matches.normalize,
    `Selmer.SwitchRing.Frame.family,
    `Selmer.SwitchRing.AtTower.rule,
    `Selmer.SwitchRing.integral_family,
    `Selmer.MixedTrace.Data.Input.common_matrix,
    `Selmer.ArithDual.Cohomology.of_euler,
    `Selmer.KummerPreimage.Tower.torsionSequence]
  checkRoute env `Selmer.SwitchRing.Baseline.changed_good [
    `Selmer.SwitchRing.Baseline.changed_all]
  checkRoute env `Selmer.SwitchRing.Frame.chart_site [
    `Selmer.SwitchRing.Frame.geometric_site_rank]
  checkRoute env `Selmer.GoodPlace.Reduction.finite_kummer [
    `Selmer.GoodPlace.Reduction.kummer_iff]
  checkRoute env `Selmer.GoodPlace.Omitted.preimage [
    `Selmer.GoodPlace.Omitted.geometric_eq]
  checkRoute env `Selmer.ArithInv.Spans.precision_inv [
    `Selmer.ArithInv.Spans.precision]
  checkRoute env `Selmer.ArithInv.Spans.homotopy [
    `Selmer.ArithInv.Spans.unique]
  checkRoute env `Selmer.SwitchRing.Frame.from_points [
    `Selmer.Cyclo.Data.Geometric.frameAt_compatible,
    `Selmer.Cyclo.Data.Geometric.tower,
    `Selmer.KummerPreimage.Tower.reframe,
    `Selmer.SwitchRing.Frame.family,
    `Selmer.SwitchRing.Frame.arithmetic_input,
    `Selmer.SwitchRing.Frame.transition,
    `Selmer.SwitchRing.Frame.universal_sim,
    `Selmer.SwitchRing.Frame.baseLevel,
    `Selmer.Cyclo.Data.specialize_injective,
    `Selmer.ArithInv.Control.construct_matching,
    `Selmer.ArithInv.Control.construct,
    `Selmer.ArithInv.Step.primePower,
    `Selmer.ArithDual.Cohomology.of_euler,
    `Selmer.MixedTrace.Data.Input.of_cohomology,
    `Selmer.SwitchRing.geometric_family,
    `Selmer.SwitchRing.GeometricPlaces.baseline,
    `Selmer.SwitchRing.AtTower.rule,
    `Selmer.KummerPreimage.Wild.tower_ordinary,
    `Selmer.KummerPreimage.Tower.Points.Decomposition.certified,
    `Selmer.KummerPreimage.Tower.saturated,
    `Selmer.KummerPreimage.Tower.Place.identify,
    `Selmer.KummerPreimage.Tower.torsionSequence,
    `Selmer.KummerPreimage.Tower.primaryModule,
    `Selmer.SwitchRing.geometricLayers,
    `Selmer.SwitchRing.baseline_family,
    `Selmer.PositiveQuotient.split_terms,
    `Selmer.SwitchRing.Baseline.integral,
    `Selmer.SwitchRing.Baseline.control,
    `Selmer.SwitchRing.FixedDiagram.matching,
    `Selmer.SwitchRing.integral_family,
    `Selmer.MixedTrace.Data.Input.common_matrix,
    `Selmer.QuotientKernel.equiv,
    `Selmer.KummerPreimage.Ordinary.comparisons,
    `Selmer.AllPlaces.Cover.dual]
  checkRoute env `Selmer.SwitchRing.Frame.geometric_site [
    `Selmer.WeilTower.Site.geometric,
    `Selmer.WeilLocal.Data.fixedChart,
    `Selmer.WeilLocal.Data.primitive,
    `Selmer.KummerPreimage.Tower.Points.exists_decomposition,
    `Selmer.KummerPreimage.Tower.Points.generators,
    `Selmer.KummerPreimage.Tower.Points.decomposition]
  checkRoute env `Selmer.SwitchRing.Frame.wild_site [
    `Selmer.WeilTower.Site.ordinary,
    `Selmer.WeilTower.diagonal,
    `Selmer.KummerPreimage.Wild.Reduction.positive_dimension,
    `Selmer.WeilTower.line_generator,
    `Selmer.WeilTower.line_dimension]
  checkRoute env `Selmer.SwitchRing.Frame.geometric_site_rank [
    `Selmer.SwitchRing.Frame.geometric_site,
    `Selmer.KummerPreimage.Tower.Points.Decomposition.freeRank]
  checkRoute env `Selmer.SwitchRing.Frame.Simultaneous.geometric [
    `Selmer.GoodPlace.Omitted.geometric_eq,
    `Selmer.GoodPlace.Omitted.inertia_iff]
  checkRoute env `Selmer.SwitchRing.Baseline.changed_geometric [
    `Selmer.SwitchRing.LocalPoints.switched_zero,
    `Selmer.KummerPreimage.Away.correct]
  checkRoute env `Selmer.PrimeWindow.adaptive [
    `Selmer.PrimeWindow.every_exposure,
    `Selmer.PrimeWindow.mix,
    `Selmer.PrimeWindow.uniform_law,
    `Selmer.PrimeWindow.failure,
    `Selmer.PrimeWindow.frontier_bound]
  checkRoute env `Selmer.Line.correction_bound [
    `Selmer.Line.Process.estimates,
    `Selmer.Line.Process.eliminate,
    `Selmer.Line.Plane.probability,
    `Selmer.Line.Global.lift,
    `Selmer.Line.Diagram.correct,
    `Selmer.Line.Plane.width_exists]
  IO.println "All selected dependencies were present."
