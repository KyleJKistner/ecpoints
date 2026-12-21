#!/usr/bin/env bash
set -eu -o pipefail
cd "$(dirname "$0")"
if [ "$#" -eq 0 ]; then
  lake build
  exec lake env bash check.sh prepared
fi
test "$1" = prepared
sandbox="$(mktemp -d)"
trap 'rm -rf "$sandbox"' EXIT
cp Selmer.lean Replay.lean Reach.lean "$sandbox/"
mkdir "$sandbox/Selmer"
cp Selmer/*.lean "$sandbox/Selmer/"
# Keep local sources and newly compiled modules ahead of the package cache.
IFS=: read -r -a paths <<< "$LEAN_PATH"
export LEAN_PATH="$sandbox"
for d in "${paths[@]}"; do
  if [[ "$d" != /* ]]; then d="$PWD/$d"; fi
  export LEAN_PATH="$LEAN_PATH:$d"
done
cd "$sandbox"
lean --version
test "$(lean --version | cut -c 1-20)" = "Lean (version 4.19.0"
# Each row is independent of its peers. Limit parallelism on a small host
# with SELMER_SERIAL=1. Check every local import from freshly built files.
check_batch() {
  local module file job
  local -a jobs=()
  for module in "$@"; do
    file="Selmer/$module.lean"
    if [ "${SELMER_SERIAL:-0}" = 1 ]; then
      echo "Checking $file"
      lean --trust=0 -DwarningAsError=true -o "Selmer/$module.olean" "$file"
    else
      lean --trust=0 -DwarningAsError=true -o "Selmer/$module.olean" "$file" > "$module.log" 2>&1 &
      jobs+=("$!")
    fi
  done
  local failed=0
  for job in "${jobs[@]}"; do wait "$job" || failed=1; done
  for module in "$@"; do
    if [ -f "$module.log" ]; then
      echo "Checking Selmer/$module.lean"
      cat "$module.log"
    fi
  done
  test "$failed" = 0
}
check_batch Translation Pairing Reduction
check_batch Frobenius Normalize FibreCup
check_batch Boundary Comparison Trace
check_batch OldPrimes Tail Perfect
check_batch EquationSix Inflation Presentation
check_batch Transport MatrixWitness Primitive
check_batch Switch Duality Witness
check_batch Precision Assembly Difference
check_batch Residual Inertia Drift Omission
check_batch Stress Fiber Excision
check_batch Sampling Probe GroupLaw
check_batch Exposure Trials Support
check_batch Atoms Selection Rates
check_batch Marked Relative Uniform
check_batch Boxes Repeats Scalar
check_batch Increments Kummer ClassCounts
check_batch Large PrimeSelection
check_batch Discrepancy
check_batch PrimeLaw
check_batch Bar JetCoeff LocalQuotient Reciprocity
check_batch RawFibre Residue Active
check_batch TraceExtension BarSymmetry CochainLift
check_batch Subcomplex Auxiliary
check_batch Identification
check_batch Arithmetic
check_batch Transfer
check_batch ContinuousFibreSpace CyclotomicProduct KummerAction
check_batch ContinuousFibrePositive KummerActionLocal ProjectiveTables
check_batch ContinuousFibreDiagram CyclotomicInertia KummerActionOld
check_batch KummerActionDescent KummerActionSilent ProjectiveTablesContinuous
check_batch ContinuousFibreProjective KummerActionPlaces ProjectiveTablesReduction
check_batch ContinuousFibre ContinuousTailBar KummerActionRefine
check_batch ContinuousTailExtension ProjectiveTablesFibre ProjectiveTablesRing
check_batch ContinuousTail ProjectiveTablesSocle ResidualRows
check_batch ContinuousTailExact ResidualSplitting RowsReduction
check_batch Measured ProjectiveTablesTrace RowsDiagram
check_batch ProjectiveTablesPositive RowsHalf ScalarRealization
check_batch LocalSwitch MarkedCarry RowsJet
check_batch Marking ProjectiveTablesBasis RowsLow
check_batch MarkedPair ProjectiveTablesLow RowsInvariants
check_batch ActionSwitch RowsClasses ScalarRealH2
check_batch DirichletCharacters ScalarRealH3 SplittingTransfer
check_batch DirichletCRT ScalarRealHomotopy SplittingFibre
check_batch ContinuousSwitch ContinuousTailReduction RowsGlobal
check_batch ContinuousTailPT SplittingRank
check_batch ContinuousTailField SplittingJet
check_batch SwitchResidual
check_batch KummerActionMarks LocalCharts
check_batch KummerActionSwitch LocalChartsActive SwitchIdentification
check_batch LocalChartsDivided SwitchOriginal
check_batch ExcisionTraceArrow MarkedMatching OldContinuous
check_batch ExcisionMaps ExcisionTraceChain OldContinuousModel
check_batch ExcisionTrace OldContinuousBasis OldContinuousRecord
check_batch ExcisionMapsProduct ExcisionTraceProcyclic OldContinuousDescent
check_batch ExcisionMapsRight ExcisionTraceOmission RowsDimensions
check_batch RowsAdjoint RowsTransfer SwitchLifted
check_batch RowsArrow RowsPlaces SwitchTheorem
check_batch RowsAlignment
check_batch RowsExcision
check_batch Surj Variation
check_batch SurjCup
check_batch LocalNorm SectionBar SpanLocal
check_batch SectionOmission SpanTransfer SwitchBasis
check_batch SectionHomotopy SpanModels SwitchDescent
check_batch SpanOmission
check_batch SpanEndpoint
check_batch Coprime WidthTwo
check_batch WidthTwoGraphs
check_batch WidthTwoLabel
check_batch WidthTwoSampling
check_batch DivisibleCharacter FibreQuotient FibreSubgroup
check_batch DivisibleCharacterRat FibreMorphism FibreSubgroupLocal
check_batch GlobalTorsionCocycle MixedModelBasis MixedModelFree
check_batch GlobalTorsion MixedModelProjective MixedTraceInjective
check_batch MixedModelData MixedTraceBase PairedRigidity
check_batch MixedComparison MixedModel MixedTrace
check_batch MixedCup PositiveQuotient QuotientKernel
check_batch FibreKernel MixedTraceModel PositiveQuotientFibre
check_batch MixedRealization PositiveQuotientShort ResidualSelmerEquiv
check_batch PositiveQuotientChange SpecializedSelmer
check_batch AllPlacesInflation CommonPresentation DivisibleCharacterPrimary
check_batch AllPlaces KummerControlIntegral MixedStep
check_batch AllPlacesDual KummerControl MixedRigidity
check_batch KummerControlColumns SwitchRing TwistFamily
check_batch KummerControlShort SwitchRingLocal
check_batch KummerControlDiagonal KummerPreimageTower SwitchEvaluation
check_batch KummerControlRank KummerPreimage SwitchRingVector
check_batch KummerPreimagePlaces SwitchMatrix
check_batch MixedTraceResidual
check_batch MixedExcisionSpan NonflatExample
check_batch MixedExcision MixedTraceResidualModel
check_batch MixedExcisionMarked OrdinaryControl
check_batch MixedExcisionTarget SwitchKummer
check_batch SwitchIntegral
check_batch SwitchJetVector SwitchPrefix SwitchSubstitution
check_batch SwitchRead SwitchSigned
check_batch SwitchSlope
check_batch SwitchJoint
check_batch SwitchSite
check_batch SwitchFrobenius
check_batch SwitchAny
check_batch ArithDualComplex AutomaticSplit GeoPivot
check_batch GeoTower GoodPlaceLang HilbertScalar
check_batch LineGroup LinePoisson PrimeAdvanceCount
check_batch PrimeAdvanceScalar ScalarTwists WeilLocalScalar
check_batch WildReduction
check_batch ArithDualCD ArithDualCup ArithDualEulerRank
check_batch ConstantPositive CycloQuotient GeoColumns
check_batch GeoDecompose GeoInfinite GeoOrder
check_batch LineLaw LineLocal PrimeAdvanceBoxes
check_batch PrimeAdvanceInterval PrimeAdvanceMoments WeilLocalTransfer
check_batch WildKummer
check_batch ArithDualEulerRow ArithDualLocal ArithDualPT
check_batch CycloDigits FixedDiagram GeoModel
check_batch GeoTate GoodPlaceReduction LinePoissonExistence
check_batch LineTests PrimeAdvanceBudget TowerScalars
check_batch WeilLocalCoordinates WeilTowerSpan WildResidual
check_batch ArithDualTrace BaselineControl CycloArithmetic
check_batch GeoControl GeoDivision GoodPlaceLocal
check_batch LineCohomology PrimeAdvanceLaw TowerSequence
check_batch WeilLocalIsotropy WeilTowerLine WildOrdinary
check_batch ArithDualEuler AwayDivision BaselineFamily
check_batch CycloRamification GeoRational GoodPlaceGlobal
check_batch LineDuality PrimeAdvanceTail TowerAtPlace
check_batch WeilLocalMixed WeilLocalPower WeilTowerDiagonal
check_batch WildPoints
check_batch ArithDual AwayKummer CycloScalar
check_batch FrameNilpotent GeoGenerators GoodPlaceTower
check_batch LineDimensions PrimeAdvanceExposure WeilLocalChart
check_batch WildTower
check_batch ArithInvLift CycloBasis GeoFree
check_batch GeoIndex GeoLimit GoodPlaceControl
check_batch LineElimination PrimeAdvanceSearch WeilLocalConstant
check_batch WildDual
check_batch ArithInvOne ArithInvPrime GeoLattice
check_batch GeoMatrix GeoPositive LineRecording
check_batch PrimeAdvanceHistory WeilLocalFixed WeilTowerEuler
check_batch ArithInvBoundary ArithInvTwo GeoCyclo
check_batch GeoRankGrowth LineConclusion PrimeAdvanceAdaptive
check_batch RootLifting TowerChoice WeilLocalPlaces
check_batch ArithInvFree GeoRank LineDescent
check_batch LineSpecific RootDescent TowerBaseline
check_batch WeilTowerReduction
check_batch ArithInvBuild AwayTwist GeoBaseline
check_batch LineFixedField LinePlaces RootSurjection
check_batch TowerFamily WeilLocal
check_batch ArithInvMatch AwayUniform FramePair
check_batch GeoRankOrder LineDensity LineRelative
check_batch LineRetained WeilTowerSite
check_batch ArithInvCyclic AwaySilent FrameReduction
check_batch GeoFrame GeoRankChart LineJoint
check_batch WeilTowerOrdinary
check_batch ArithInvIso AwayReduction FrameCharacter
check_batch FrameInput FrameWeil LineStrata
check_batch WeilTowerSeparated
check_batch ArithInv AwayGood FrameArithmetic
check_batch FrameFamily TraceGenerator
check_batch ArithInvSpan FrameAugment FrameConvert
check_batch FrameEuler FrameOmitted FramePointTwist
check_batch FrameSite FrameTate
check_batch ArithInvUnique FrameAugmentFirst FrameDivisionRoot
check_batch FramePoints FrameTateDomain FrameTateWeil
check_batch FrameTuples GeoRankSite WeilTowerFrame
check_batch ArithInvPrecision FrameCoefficient FrameFixed
check_batch FrameGenerator FrameGraphLift FrameMultiplier
check_batch FrameUniversal GeoRankPlace
check_batch ArithInvRead FrameCanonical FrameTupleOrder
check_batch ArithInvFinite FrameNormTower FrameSigned
check_batch ArithInvCanonical FramePresentations FrameTupleSign
check_batch ArithInvExact FrameOrbit
check_batch FrameNormSigned
echo "Checking Selmer.lean"
lean --trust=0 -DwarningAsError=true -o Selmer.olean Selmer.lean
lean --run Replay.lean
lean --trust=0 -DwarningAsError=true --run Reach.lean
