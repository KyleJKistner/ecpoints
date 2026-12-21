import Selmer

/-!
The elaborated types provide a quick way to inspect the quantifiers.
This file is supplementary. Replay.lean checks the combined project.
-/

set_option pp.universes false
set_option pp.deepTerms true
set_option pp.maxSteps 500000
set_option pp.proofs false
open Selmer

#check SwitchRing.Frame.canonical_family
#print SwitchRing.Frame.Simultaneous
#print SwitchRing.Frame.HasDet
#print Cyclo.Data
#print Cyclo.Data.Geometric
#print ArithInv.LocalRoots
#print ArithInv.Roots
#print SwitchRing.FixedDiagram
#print WeilTower.Site
#print SwitchRing.Frame.LocalChart
#check SwitchRing.Frame.chart_site
#check SwitchRing.Frame.wild_site
#check SwitchRing.Frame.zero_site
#check SwitchRing.Baseline.changed_good
#check GoodPlace.Omitted.preimage
#check SwitchRing.Frame.Simultaneous.geometric
#check ArithInv.Spans.exact
#check ArithInv.Spans.canonical
#check ArithInv.Spans.canonical_support
#check PrimeWindow.adaptive
#check Line.correction_bound
#check SwitchRing.frobenius_of_realization

#print SwitchRing.Frame.Arithmetic.ColumnsAgree
#check SwitchRing.Frame.Arithmetic.of_columns
#check SwitchRing.Frame.Arithmetic.signed_family
#print Line.Process.FixedInputs
#print Line.Process.ComparisonOn
#print Line.PrimeTable
#print Line.LocallyComputed
#print Line.Poisson.Distribution
#print Line.Poisson.Independent.CountEstimate
#check Line.poisson_bound
#print Line.Slice
#check Line.stratified
#print Line.Record.RelativeQuadratics
#check Line.Record.diagonal_level
#check Line.Record.level_quadratic
#print Line.Process.RelativeInputs
#print Line.Record.AtLevel
#print Line.Poisson.Weights
#print Line.LocalProfile
#print Line.LocalProfile.shift
#check Line.Poisson.Distribution.translate
#check Line.retained_bound
#check Line.Slice.tested
#print Line.Process.escaped
#print Line.DescentModel
#print ArithInv.Matches
#print MixedModel.Data.Normalized
#print SwitchRing.Frame.ComputedSite
#print PrimeWindow.Tested

#print SwitchRing.Frame.Arithmetic.TateData
#print SwitchRing.Frame.Arithmetic.TateData.WeilLevels
#print SwitchRing.Frame.Arithmetic.Augment
#print SwitchRing.Frame.Arithmetic.normZero
#print SwitchRing.Frame.Arithmetic.rotate
#print SwitchRing.Frame.Arithmetic.pointScalar
#print SwitchRing.Frame.Arithmetic.total
#check SwitchRing.Frame.Arithmetic.TateData.domain
#check SwitchRing.Frame.Arithmetic.TateData.coefficient
#check SwitchRing.Frame.Arithmetic.TateData.coefficient_unique
#check SwitchRing.Frame.Arithmetic.TateData.coefficient_injective
#check SwitchRing.Frame.Arithmetic.TateData.coefficient_precision
#check SwitchRing.Frame.Arithmetic.TateData.star_fixed
#check SwitchRing.Frame.Arithmetic.TateData.residue_f
#check SwitchRing.Frame.Arithmetic.TateData.WeilLevels.unique
#check SwitchRing.Frame.Arithmetic.TateData.WeilLevels.lc_multiplier
#check SwitchRing.Frame.Arithmetic.TateData.multiplier_reduce
#check SwitchRing.Frame.Arithmetic.TateData.multiplier_lc
#check SwitchRing.Frame.Arithmetic.tuple_relations
#check SwitchRing.Frame.Arithmetic.tupleModel
#check SwitchRing.Frame.Arithmetic.Augment.first_columns
#check SwitchRing.Frame.Arithmetic.Augment.signed_columns
#check SwitchRing.Frame.Arithmetic.Augment.coordinate_total
#print SwitchRing.Frame.Arithmetic.Presentations
#print SwitchRing.Frame.Arithmetic.TupleTransport
#check SwitchRing.Frame.Arithmetic.orbit_sign
#check SwitchRing.Frame.Arithmetic.Augment.orbit_total
#check SwitchRing.Frame.Arithmetic.presentations_of_columns
#check SwitchRing.Frame.Arithmetic.norm_family
#check Line.Poisson.Series.exists_distribution
#check Line.Poisson.Distribution.unique
#check Line.Poisson.Series.canonical
#check Line.Poisson.Series.atom
