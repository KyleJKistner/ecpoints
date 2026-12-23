/-
Adapted from OpenAI, openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Licensed under the Apache License, Version 2.0. See OpenAI-LICENSE.txt.
Changes: select the dependencies of seven results, import constructor modules
directly, and rename the assembled theorems. No constructor proof was changed.
The map from each local name to its source is in ComparisonNames.json.
-/
import OAI.NumberTheory.Transcendence.Arith.CFT.Lower
import OAI.NumberTheory.Transcendence.Arith.CFT.NormCharacter
import OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity
import OAI.NumberTheory.Transcendence.Arith.Cyclo.Auxiliary
import OAI.NumberTheory.Transcendence.Arith.Diophantine.Fixed
import OAI.NumberTheory.Transcendence.Arith.Gauge.Minkowski
import OAI.NumberTheory.Transcendence.Arith.Geometry.ClipBoth
import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference
import OAI.NumberTheory.Transcendence.Arith.Prime.Chebotarev
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory
import OAI.NumberTheory.Transcendence.Compiler.Core.Pack
import OAI.NumberTheory.Transcendence.Compiler.Recipe.Proof
import OAI.NumberTheory.Transcendence.Compiler.Slots.Proof
import OAI.NumberTheory.Transcendence.Curves.Connectivity
import OAI.NumberTheory.Transcendence.Curves.Cover.Descent
import OAI.NumberTheory.Transcendence.Curves.Cover.Existence
import OAI.NumberTheory.Transcendence.Curves.Dlog
import OAI.NumberTheory.Transcendence.Curves.Localization.Carrier
import OAI.NumberTheory.Transcendence.Curves.Localization.Packet
import OAI.NumberTheory.Transcendence.Curves.Localization.Trace
import OAI.NumberTheory.Transcendence.Curves.Paths.Affine
import OAI.NumberTheory.Transcendence.Curves.Paths.Cuts
import OAI.NumberTheory.Transcendence.Curves.Paths.KillOne
import OAI.NumberTheory.Transcendence.Curves.RCost.Bridges
import OAI.NumberTheory.Transcendence.Curves.RCost.Height
import OAI.NumberTheory.Transcendence.Curves.RCost.StandardMany
import OAI.NumberTheory.Transcendence.Curves.Shrink
import OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralProof
import OAI.NumberTheory.Transcendence.Curves.Taylor.WindowProof
import MRField.Release.MRGeometry.Selected.ComparisonProof
import OAI.NumberTheory.Transcendence.Deep.Absolute.PPRightStep
import MRField.Release.MRGeometry.Selected.UnitComparison
import OAI.NumberTheory.Transcendence.Deep.Artin.BettiProof
import OAI.NumberTheory.Transcendence.Deep.Artin.Curve
import OAI.NumberTheory.Transcendence.Deep.Artin.Full
import OAI.NumberTheory.Transcendence.Deep.Artin.IntegralProof
import OAI.NumberTheory.Transcendence.Deep.Artin.Proper
import OAI.NumberTheory.Transcendence.Deep.Et.CellContinuous
import OAI.NumberTheory.Transcendence.Deep.Et.Coherence
import OAI.NumberTheory.Transcendence.Deep.Et.FiniteProof
import OAI.NumberTheory.Transcendence.Deep.Et.IntegralBC
import OAI.NumberTheory.Transcendence.Deep.Et.LocalBC
import OAI.NumberTheory.Transcendence.Deep.Frob.Assembly
import OAI.NumberTheory.Transcendence.Deep.Frob.AssemblyProof
import OAI.NumberTheory.Transcendence.Deep.Frob.BaseChange
import OAI.NumberTheory.Transcendence.Deep.Frob.Relative
import OAI.NumberTheory.Transcendence.Deep.Frob.RelativeAssembly
import OAI.NumberTheory.Transcendence.Deep.Integral.PrimitiveProof
import OAI.NumberTheory.Transcendence.Deep.Leading.Extraction
import OAI.NumberTheory.Transcendence.Deep.Leading.LogGammaProof
import OAI.NumberTheory.Transcendence.Deep.Leading.Rigidity
import OAI.NumberTheory.Transcendence.Deep.Leading.Strengthening
import OAI.NumberTheory.Transcendence.Deep.Lisse.CellPBCProof
import OAI.NumberTheory.Transcendence.Deep.Lisse.EtTransportProof
import OAI.NumberTheory.Transcendence.Deep.PBC.Devissage
import OAI.NumberTheory.Transcendence.Deep.PBC.PointNorm
import OAI.NumberTheory.Transcendence.Deep.PBC.ProperBC
import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing
import OAI.NumberTheory.Transcendence.Deep.Primitive.FPPair
import OAI.NumberTheory.Transcendence.Deep.Primitive.Primitive
import OAI.NumberTheory.Transcendence.Deep.Primitive.UltraPair
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Arch
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.ChartFacts
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Formula
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.HeightFacts
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Hyperplane
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.InductionProof
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.SmoothGeneric
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Symbol
import OAI.NumberTheory.Transcendence.Deep.RZ.Elementary
import OAI.NumberTheory.Transcendence.Deep.RZ.Rigidity
import OAI.NumberTheory.Transcendence.Deep.RZ.RigidityProof
import OAI.NumberTheory.Transcendence.Deep.Relative.Assembly
import OAI.NumberTheory.Transcendence.Deep.Tray.GrFiniteProof
import OAI.NumberTheory.Transcendence.Deep.Tray.LocalityProof
import OAI.NumberTheory.Transcendence.Deep.Tray.Poincare
import OAI.NumberTheory.Transcendence.Deep.TraySh.SchemeUProof
import OAI.NumberTheory.Transcendence.Deep.Vertical.Coordinate
import OAI.NumberTheory.Transcendence.Deep.Vertical.Provision
import OAI.NumberTheory.Transcendence.Deep.Weil.BettiTheory
import OAI.NumberTheory.Transcendence.Deep.Weil.Bounded
import OAI.NumberTheory.Transcendence.Deep.Weil.DeRham
import OAI.NumberTheory.Transcendence.Deep.Weil.NodeResolve
import OAI.NumberTheory.Transcendence.Deep.Weil.PencilGeometry
import OAI.NumberTheory.Transcendence.Deep.Weil.TraceGraph
import OAI.NumberTheory.Transcendence.Deep.Weil.Weight
import OAI.NumberTheory.Transcendence.Eff.DNF
import OAI.NumberTheory.Transcendence.Eff.QE
import OAI.NumberTheory.Transcendence.Geo.Affine.AmbientReduction
import OAI.NumberTheory.Transcendence.Geo.Affine.CellCoverProof
import OAI.NumberTheory.Transcendence.Geo.Affine.Detection
import OAI.NumberTheory.Transcendence.Geo.Affine.DetectionForms
import OAI.NumberTheory.Transcendence.Geo.Affine.Jouanolou
import OAI.NumberTheory.Transcendence.Geo.Affine.MarkedProof
import OAI.NumberTheory.Transcendence.Geo.Affine.MarkedReduction
import OAI.NumberTheory.Transcendence.Geo.Affine.SuspensionModel
import OAI.NumberTheory.Transcendence.Geo.Affine.SuspensionSpanProof
import OAI.NumberTheory.Transcendence.Geo.Affine.SuspensionTransfer
import OAI.NumberTheory.Transcendence.Geo.Affine.WLBoundaryProof
import OAI.NumberTheory.Transcendence.Geo.Affine.WLCompact
import OAI.NumberTheory.Transcendence.Geo.Affine.WLSliceProof
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.EtaleStep
import OAI.NumberTheory.Transcendence.Geo.Analytic.Dolbeault
import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmpProof
import OAI.NumberTheory.Transcendence.Geo.Analytic.PuncturedProof
import OAI.NumberTheory.Transcendence.Geo.Analytic.RungeVanishing
import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegularProof
import OAI.NumberTheory.Transcendence.Geo.Betti.KunBProof
import OAI.NumberTheory.Transcendence.Geo.Betti.ProjectiveProof
import OAI.NumberTheory.Transcendence.Geo.Betti.ZonePD
import OAI.NumberTheory.Transcendence.Geo.Betti.ZonePurity
import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneSupport
import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneTrace
import OAI.NumberTheory.Transcendence.Geo.Deligne.BuildComparison
import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
import OAI.NumberTheory.Transcendence.Geo.Deligne.GeometryAssembly
import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedAssembly
import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
import OAI.NumberTheory.Transcendence.Geo.Kahler.HodgePolarProof
import OAI.NumberTheory.Transcendence.Geo.Kahler.LogPurityProof
import OAI.NumberTheory.Transcendence.Geo.Kahler.PolarProof
import OAI.NumberTheory.Transcendence.Geo.Katz.Conclusion
import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
import OAI.NumberTheory.Transcendence.Geo.Log.CohProof
import OAI.NumberTheory.Transcendence.Geo.Log.ComparisonProof
import OAI.NumberTheory.Transcendence.Geo.Log.DivisorProof
import OAI.NumberTheory.Transcendence.Geo.Log.EvalProof
import OAI.NumberTheory.Transcendence.Geo.Log.OpenProof
import OAI.NumberTheory.Transcendence.Geo.Log.ResidueProof
import OAI.NumberTheory.Transcendence.Geo.Ncf.Assembly
import OAI.NumberTheory.Transcendence.Geo.Ncf.SiteProof
import OAI.NumberTheory.Transcendence.Geo.PD.DualB
import OAI.NumberTheory.Transcendence.Geo.PD.Rigidity
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
import OAI.NumberTheory.Transcendence.Geo.QC.GAGAProof
import OAI.NumberTheory.Transcendence.Geo.QC.PSpaceProof
import OAI.NumberTheory.Transcendence.Geo.QC.Projective
import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
import OAI.NumberTheory.Transcendence.Geo.Topos.ContinuityProof
import OAI.NumberTheory.Transcendence.Groups.Chevalley.Theorem
import OAI.NumberTheory.Transcendence.Groups.RSys.Equation
import OAI.NumberTheory.Transcendence.Groups.Structure.Levi
import OAI.NumberTheory.Transcendence.Lefschetz.CellProofs
import OAI.NumberTheory.Transcendence.Lefschetz.HBFiniteProof
import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometryProof
import OAI.NumberTheory.Transcendence.MumfordTate.B.Clash
import OAI.NumberTheory.Transcendence.MumfordTate.B.HeightEstimate
import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketBegin
import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketConclusion
import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketDispatch
import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketSend
import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketService
import OAI.NumberTheory.Transcendence.MumfordTate.D.Proof
import OAI.NumberTheory.Transcendence.MumfordTate.E.Common
import OAI.NumberTheory.Transcendence.MumfordTate.E.OrbitTheorem
import OAI.NumberTheory.Transcendence.MumfordTate.F.Classes
import OAI.NumberTheory.Transcendence.MumfordTate.F.IntegralSlope
import OAI.NumberTheory.Transcendence.MumfordTate.F.LocalFacts
import OAI.NumberTheory.Transcendence.MumfordTate.F.Measured
import OAI.NumberTheory.Transcendence.MumfordTate.F.SensorProof
import OAI.NumberTheory.Transcendence.MumfordTate.F.Simulation
import MRField.Release.MRGeometry.Selected.Assembly
import MRField.Release.MRGeometry.Selected.ComparisonAssembly
import OAI.NumberTheory.Transcendence.MumfordTate.G.Concrete
import OAI.NumberTheory.Transcendence.MumfordTate.G.Core
import OAI.NumberTheory.Transcendence.MumfordTate.G.Established
import OAI.NumberTheory.Transcendence.MumfordTate.G.Height
import OAI.NumberTheory.Transcendence.MumfordTate.G.Hodge
import OAI.NumberTheory.Transcendence.MumfordTate.G.ModelAssembly
import OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem
import OAI.NumberTheory.Transcendence.MumfordTate.G.Results
import OAI.NumberTheory.Transcendence.MumfordTate.L.ArchProof
import OAI.NumberTheory.Transcendence.MumfordTate.L.Compile
import OAI.NumberTheory.Transcendence.MumfordTate.L.JetProof
import OAI.NumberTheory.Transcendence.MumfordTate.L.SlotProof
import OAI.NumberTheory.Transcendence.MumfordTate.L.Split
import OAI.NumberTheory.Transcendence.MumfordTate.L.Stage
import OAI.NumberTheory.Transcendence.MumfordTate.L.StretchProof
import OAI.NumberTheory.Transcendence.MumfordTate.L.WholeProof
import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineAll
import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineFinal
import OAI.NumberTheory.Transcendence.MumfordTate.M.AffinePadding
import OAI.NumberTheory.Transcendence.MumfordTate.M.ArchProof
import OAI.NumberTheory.Transcendence.MumfordTate.M.EtProof
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamLineAssembly
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamSpread
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamTameConstruction
import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkArchMarker
import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkEtZero
import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkMarkerSpread
import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkModelApprox
import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkReaderProof
import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkRescale
import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkScalarArch
import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkSpark
import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkSurvivalProof
import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoBubbleApprox
import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoEngine
import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoFarmLive
import OAI.NumberTheory.Transcendence.MumfordTate.M.SkeletonActual
import OAI.NumberTheory.Transcendence.MumfordTate.M.SkeletonProof
import OAI.NumberTheory.Transcendence.MumfordTate.M.SupplyAssembly
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ActualProof
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheoryProof
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtActionMod
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ForgetToQ
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameMixed
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodCross
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.RealGeometry
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Reduction
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysFacts
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysTheory
import OAI.NumberTheory.Transcendence.MumfordTate.Refine.PunchStep
import OAI.NumberTheory.Transcendence.MumfordTate.Refine.RHStep
import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Resolution
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree
import OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity
import OAI.NumberTheory.Transcendence.Tensor.Robust.Final
import OAI.NumberTheory.Transcendence.Tensor.Sensor.Core
import OAI.NumberTheory.Transcendence.Tensor.Sensor.Principle
import OAI.NumberTheory.Transcendence.Tensor.Sensor.Transfer
import OAI.NumberTheory.Transcendence.Tensor.Tropical.Crossing
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz

namespace MRGeometry.Assembly

theorem structureTheory :
    OAI.NumberTheory.Transcendence.Groups.StructureTheory :=
  @OAI.NumberTheory.Transcendence.Groups.StructureTheory.assemblyStep

private theorem part002 :
    OAI.NumberTheory.Transcendence.Analytic.FilteredComparison :=
  @OAI.NumberTheory.Transcendence.Analytic.FilteredComparison.assemblyStep

private theorem part003 :
    OAI.NumberTheory.Transcendence.LogSch.DivisorFacts :=
  @OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.assemblyStep

private theorem part004 :
    OAI.NumberTheory.Transcendence.SnPair.ResidueFacts :=
  @OAI.NumberTheory.Transcendence.SnPair.assemblyStepResidue
    (@part003)

private theorem part005 :
    OAI.NumberTheory.Transcendence.Analytic.Punctured.Calculation :=
  @OAI.NumberTheory.Transcendence.Analytic.Punctured.Calculation.assemblyStep

private theorem part006 :
    OAI.NumberTheory.Transcendence.Analytic.LogPurity :=
  @OAI.NumberTheory.Transcendence.Analytic.LogPurity.assemblyStep
    (@part002)
    (@part003)
    (@part004)
    (@part005)

private theorem part007.{«u»} :
    OAI.NumberTheory.Transcendence.QC.CohFinite.{«u»} :=
  @OAI.NumberTheory.Transcendence.QC.CohFinite.assemblyStep.{«u»}

private theorem part008 :
    OAI.NumberTheory.Transcendence.LogFam.EvalFacts :=
  @OAI.NumberTheory.Transcendence.LogFam.EvalFacts.assemblyStep
    (@part007.{0})

private theorem part009 :
    OAI.NumberTheory.Transcendence.Analytic.RungeVanishing :=
  @OAI.NumberTheory.Transcendence.Analytic.RungeVanishing.assemblyStep

private theorem part010 :
    OAI.NumberTheory.Transcendence.QC.GAGA :=
  @OAI.NumberTheory.Transcendence.QC.GAGA.assemblyStep
    (@part009)

private theorem part011 :
    OAI.NumberTheory.Transcendence.Geo.LogOpenComparison :=
  @OAI.NumberTheory.Transcendence.Geo.LogOpenComparison.assemblyStep
    (@part003)

private theorem part012 :
    OAI.NumberTheory.Transcendence.Geo.LogComparison :=
  @OAI.NumberTheory.Transcendence.Geo.LogComparison.assemblyStep
    (@part003)
    (@part008)
    (@part010)
    (@part011)

private theorem part013 :
    OAI.NumberTheory.Transcendence.Resolution :=
  @OAI.NumberTheory.Transcendence.Resolution.assemblyStep

private theorem part014 :
    OAI.NumberTheory.Transcendence.Effective.EffQE :=
  @OAI.NumberTheory.Transcendence.Effective.EffQE.assemblyStep

private theorem part015 :
    OAI.NumberTheory.Transcendence.Geo.SA.QE :=
  @OAI.NumberTheory.Transcendence.Effective.DNF.assemblyStepQE
    (@part014)

private theorem part016 :
    OAI.NumberTheory.Transcendence.Geo.SATopology :=
  @OAI.NumberTheory.Transcendence.Geo.SATopology.assemblyStep
    (@part015)

private theorem part017 :
    OAI.NumberTheory.Transcendence.Betti.AnRegular :=
  @OAI.NumberTheory.Transcendence.Betti.AnRegular.assemblyStep
    (@part016)

private theorem part018.{«a», «b»} :
    OAI.NumberTheory.Transcendence.TopSite.LocalSlice.{«a», «b»} :=
  @OAI.NumberTheory.Transcendence.TopSite.LocalSlice.assemblyStep.{«a», «b»}

private theorem part019 :
    OAI.NumberTheory.Transcendence.BettiExcision :=
  @OAI.NumberTheory.Transcendence.BettiExcision.assemblyStep
    (@part017)
    (@part018.{0, 0})

private theorem part020 :
    OAI.NumberTheory.Transcendence.Deligne.RatioBlowup :=
  @OAI.NumberTheory.Transcendence.Deligne.RatioBlowup.assemblyStep

private theorem part021 :
    OAI.NumberTheory.Transcendence.SnPair.ProjectiveInputs :=
  @OAI.NumberTheory.Transcendence.SnPair.ProjectiveInputs.assemblyStep

private theorem part022 :
    OAI.NumberTheory.Transcendence.Deligne.ValDensity :=
  @OAI.NumberTheory.Transcendence.Deligne.ValDensity.assemblyStep
    (@part013)
    (@part021)

private theorem part023 :
    OAI.NumberTheory.Transcendence.Geo.DRComparison :=
  @OAI.NumberTheory.Transcendence.Geo.DRComparison.assemblyStep
    (@part006)
    (@part012)
    (@part013)
    (@part017)
    (@part019)
    (@part018.{0, 0})
    (@part020)
    (@part022)

private theorem part024 :
    OAI.NumberTheory.Transcendence.ZigComparison :=
  @OAI.NumberTheory.Transcendence.ZigComparison.assemblyStep
    (@part017)

private theorem part025 :
    OAI.NumberTheory.Transcendence.Cell.HBFinite :=
  @OAI.NumberTheory.Transcendence.Cell.HBFinite.assemblyStep
    (@part017)

private theorem part026 :
    OAI.NumberTheory.Transcendence.Geo.Comparison :=
  @OAI.NumberTheory.Transcendence.Geo.Comparison.assemblyStep
    (@part023)
    (@part024)
    (@part025)

private theorem part027 :
    OAI.NumberTheory.Transcendence.Geo.AnalyticFiltered :=
  @OAI.NumberTheory.Transcendence.Geo.AnalyticFiltered.assemblyStep
    (@part006)
    (@part012)
    (@part026)
    (@part020)
    (@part022)

private theorem part028 :
    OAI.NumberTheory.Transcendence.Geo.HodgeComparison :=
  @OAI.NumberTheory.Transcendence.Geo.HodgeComparison.assemblyStep
    (@part027)
    (@part006)

private theorem part029 :
    OAI.NumberTheory.Transcendence.Geo.Mixed :=
  @OAI.NumberTheory.Transcendence.Geo.Mixed.assemblyStep
    (@part028)
    (@part006)

private theorem part030 :
    OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed :=
  @OAI.NumberTheory.Transcendence.MumfordTate.FrameMixed.assemblyStep
    (@part029)

private theorem part031 :
    OAI.NumberTheory.Transcendence.MumfordTate.EmptyNatural :=
  @OAI.NumberTheory.Transcendence.MumfordTate.EmptyNatural.assemblyStep
    (@part026)

private theorem part032.{«u»} :
    OAI.NumberTheory.Transcendence.Spread.BasicFacts.{«u»} :=
  @OAI.NumberTheory.Transcendence.Spread.BasicFacts.assemblyStep.{«u»}

private theorem part033 :
    OAI.NumberTheory.Transcendence.Cell.ForgetToQ :=
  @OAI.NumberTheory.Transcendence.Cell.ForgetToQ.assemblyStep
    (@part032.{0})

private theorem part034 :
    OAI.NumberTheory.Transcendence.MumfordTate.ArchTheory :=
  @OAI.NumberTheory.Transcendence.MumfordTate.ArchTheory.assemblyStep
    (@part030)
    (@part031)
    (@part033)

private theorem part035 :
    OAI.NumberTheory.Transcendence.GmPeriodDlog :=
  @OAI.NumberTheory.Transcendence.GmPeriodDlog.assemblyStep
    (@part026)

private theorem part036 :
    OAI.NumberTheory.Transcendence.Geo.LogGammaInj :=
  @OAI.NumberTheory.Transcendence.Geo.LogGammaInj.assemblyStep
    (@part003)

private theorem part037 :
    OAI.NumberTheory.Transcendence.MumfordTate.ArchTateTheory :=
  @OAI.NumberTheory.Transcendence.MumfordTate.ArchTateTheory.assemblyStep
    (@part034)
    (@part035)
    (@part036)

private theorem part038 :
    OAI.NumberTheory.Transcendence.SchFTInduction.ChartFacts :=
  @OAI.NumberTheory.Transcendence.SchFTInduction.ChartFacts.assemblyStep

private theorem part039 :
    OAI.NumberTheory.Transcendence.ResolutionInduction.HeightFacts :=
  @OAI.NumberTheory.Transcendence.ResolutionInduction.HeightFacts.assemblyStep

private theorem part040 :
    OAI.NumberTheory.Transcendence.ResolutionInduction :=
  @OAI.NumberTheory.Transcendence.ResolutionInduction.assemblyStep
    (@part039)
    (@part013)

private theorem part041 :
    OAI.NumberTheory.Transcendence.SchFTInduction :=
  @OAI.NumberTheory.Transcendence.SchFTInduction.assemblyStep
    (@part038)
    (@part013)
    (@part040)

private theorem part042 :
    OAI.NumberTheory.Transcendence.EtCoherence :=
  @OAI.NumberTheory.Transcendence.EtCoherence.assemblyStep
    (@part032.{0})

private theorem part043.{«u», «v», «w», «a», «b»} :
    OAI.NumberTheory.Transcendence.SiteTower.Continuity.{«u», «v», «w», «a», «b»} :=
  @OAI.NumberTheory.Transcendence.SiteTower.Continuity.assemblyStep.{«u», «v», «w», «a», «b»}

private theorem part044.{«u»} :
    OAI.NumberTheory.Transcendence.EtLocalBC.{«u»} :=
  @OAI.NumberTheory.Transcendence.EtLocalBC.assemblyStep.{«u»}
    (@part042)
    (@part043.{(0+1), (0+1), 0, «u», «u»})

private theorem part045.{«u»} :
    OAI.NumberTheory.Transcendence.EtIntegralBC.{«u»} :=
  @OAI.NumberTheory.Transcendence.EtIntegralBC.assemblyStep.{«u»}
    (@part044.{«u»})
    (@part044.{(max (0+1) «u»)})

private theorem part046.{«u», «v»} :
    OAI.NumberTheory.Transcendence.EtRpushContinuous.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.EtRpushContinuous.assemblyStep.{«u», «v»}
    (@part044.{«u»})
    (@part043.{(0+1), (0+1), «v», «u», «u»})

private theorem part047.{«u», «v»} :
    OAI.NumberTheory.Transcendence.EtCompareDevissage.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.EtCompareDevissage.assemblyStep.{«u», «v»}
    (@part043.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})
    (@part043.{(0+1), (0+1), 0, «u», «u»})
    (@part045.{(max (0+1) «u»)})
    (@part046.{(max (0+1) «u»), (max (0+1) «u»)})

private theorem part048.{«u», «v»} :
    OAI.NumberTheory.Transcendence.EtCompareChow.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.EtCompareChow.assemblyStep.{«u», «v»}
    (@part043.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})
    (@part046.{(max (0+1) «u»), (max (0+1) «u»)})
    (@part045.{(max (0+1) «u»)})

private theorem part049 :
    OAI.NumberTheory.Transcendence.StrictIntegral :=
  @OAI.NumberTheory.Transcendence.StrictIntegral.assemblyStep

private theorem part050.{«u»} :
    OAI.NumberTheory.Transcendence.Deep.PBC.LineSpecialization.{«u»} :=
  @OAI.NumberTheory.Transcendence.Deep.PBC.LineSpecialization.assemblyStep.{«u»}
    (@part049)
    (@part042)
    (@part045.{0})
    (@part045.{«u»})
    (@part047.{«u», (0+1)})
    (@part043.{(0+1), (0+1), 0, 0, 0})
    (@part043.{(0+1), (0+1), 0, «u», «u»})
    (@part043.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})

private theorem part051.{«u»} :
    OAI.NumberTheory.Transcendence.EtProperBaseChange.{«u»} :=
  @OAI.NumberTheory.Transcendence.Deep.PBC.assemblyStepPBC.{«u»}
    (@part047.{«u», (0+1)})
    (@part048.{«u», (0+1)})
    (@part045.{(max (0+1) «u»)})
    (@part050.{(max (0+1) «u»)})
    (@part044.{(max (0+1) «u»)})
    (@part044.{«u»})
    (@part043.{(0+1), (0+1), 0, «u», «u»})
    (@part043.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})

private theorem part052.{«u»} :
    OAI.NumberTheory.Transcendence.EtExcision.{«u»} :=
  @OAI.NumberTheory.Transcendence.Et.assemblyStepExcision.{«u»}
    (@part051.{«u»})
    (@part045.{«u»})

private theorem part053 :
    OAI.NumberTheory.Transcendence.EtaleAnFacts :=
  @OAI.NumberTheory.Transcendence.EtaleAnFacts.assemblyStep

private theorem part054 :
    OAI.NumberTheory.Transcendence.EtBettiOneExists :=
  @OAI.NumberTheory.Transcendence.EtBettiOneExists.assemblyStep
    (@part053)
    (@part024)

private theorem part055 :
    OAI.NumberTheory.Transcendence.EtHasLineSymbol :=
  @OAI.NumberTheory.Transcendence.EtHasLineSymbol.assemblyStep
    (@part054)

private theorem part056 :
    OAI.NumberTheory.Transcendence.EtHasLineGenerator :=
  @OAI.NumberTheory.Transcendence.EtHasLineGenerator.assemblyStep
    (@part052.{0})
    (@part051.{0})
    (@part055)

private theorem part057 :
    OAI.NumberTheory.Transcendence.EtHomotopy :=
  @OAI.NumberTheory.Transcendence.EtHomotopy.assemblyStep
    (@part045.{(0+1)})
    (@part051.{0})
    (@part056)

private theorem part058 :
    OAI.NumberTheory.Transcendence.Analytic.Connectivity :=
  @OAI.NumberTheory.Transcendence.Analytic.Connectivity.assemblyStep

private theorem part059 :
    OAI.NumberTheory.Transcendence.Curves.FreeLine :=
  @OAI.NumberTheory.Transcendence.Curves.Bipartite.assemblyStepFreeLine

private theorem part060.{«u»} :
    OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.{«u»} :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assemblyStep.{«u»}

private theorem part061 :
    OAI.NumberTheory.Transcendence.Curves.Cover.RET :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.RET.assemblyStep
    (@part059)
    (@part060.{0})

private theorem part062 :
    OAI.NumberTheory.Transcendence.Curves.CurveCoord :=
  @OAI.NumberTheory.Transcendence.Curves.CurveCoord.assemblyStep

private theorem part063 :
    OAI.NumberTheory.Transcendence.Curves.CurveTopo :=
  @OAI.NumberTheory.Transcendence.Curves.CurveTopo.assemblyStep
    (@part062)

private theorem part064 :
    OAI.NumberTheory.Transcendence.Curves.CurveKillOne :=
  @OAI.NumberTheory.Transcendence.Curves.CurveKillOne.assemblyStep
    (@part061)
    (@part063)
    (@part025)

private theorem part065 :
    OAI.NumberTheory.Transcendence.Curves.Shrinking :=
  @OAI.NumberTheory.Transcendence.Curves.Shrinking.assemblyStep

private theorem part066 :
    OAI.NumberTheory.Transcendence.Curves.CurveVanish :=
  @OAI.NumberTheory.Transcendence.Curves.CurveVanish.assemblyStep
    (@part063)
    (@part065)

private theorem part067 :
    OAI.NumberTheory.Transcendence.ArtinCurve :=
  @OAI.NumberTheory.Transcendence.ArtinCurve.assemblyStep
    (@part058)
    (@part064)
    (@part066)
    (@part017)
    (@part018.{0, 0})

private theorem part068.{«u»} :
    OAI.NumberTheory.Transcendence.ArtinProper.{«u»} :=
  @OAI.NumberTheory.Transcendence.ArtinProper.assemblyStep.{«u»}
    (@part067)
    (@part051.{0})
    (@part051.{«u»})
    (@part051.{(max (0+1) «u»)})
    (@part047.{(max (0+1) «u»), 0})
    (@part047.{«u», 0})
    (@part048.{«u», 0})

private theorem part069 :
    OAI.NumberTheory.Transcendence.ArtinComparison :=
  @OAI.NumberTheory.Transcendence.ArtinComparison.assemblyStep
    (@part041)
    (@part057)
    (@part052.{0})
    (@part017)
    (@part019)
    (@part053)
    (@part068.{0})

private theorem part070 :
    OAI.NumberTheory.Transcendence.ArtinKit :=
  @OAI.NumberTheory.Transcendence.ArtinKit.assemblyStep
    (@part069)
    (@part024)
    (@part053)
    (@part025)

private theorem part071.{«v»} :
    OAI.NumberTheory.Transcendence.EtCellContinuous.{«v»} :=
  @OAI.NumberTheory.Transcendence.EtCellContinuous.assemblyStep.{«v»}
    (@part042)
    (@part043.{(0+1), (0+1), 0, «v», «v»})

private theorem part072 :
    OAI.NumberTheory.Transcendence.Cell.EtActionFacts :=
  @OAI.NumberTheory.Transcendence.Cell.EtActionFacts.assemblyStep
    (@part070)
    (@part071.{0})

private theorem part073 :
    OAI.NumberTheory.Transcendence.MumfordTate.RealizationKit :=
  @OAI.NumberTheory.Transcendence.MumfordTate.RealizationKit.assemblyStep
    (@part037)
    (@part070)
    (@part072)

theorem sysTheory :
    OAI.NumberTheory.Transcendence.MumfordTate.SysTheory :=
  @OAI.NumberTheory.Transcendence.MumfordTate.SysTheory.assemblyStep
    (@part073)

private theorem part075 :
    OAI.NumberTheory.Transcendence.Analytic.SmoothResolution :=
  @OAI.NumberTheory.Transcendence.Analytic.SmoothResolution.assemblyStep

private theorem part076 :
    OAI.NumberTheory.Transcendence.Analytic.DrCmp :=
  @OAI.NumberTheory.Transcendence.Analytic.DrCmp.assemblyStep
    (@part075)

private theorem part077 :
    OAI.NumberTheory.Transcendence.Betti.Purity :=
  @OAI.NumberTheory.Transcendence.Betti.Purity.assemblyStep

private theorem part078 :
    OAI.NumberTheory.Transcendence.Betti.TracePurity :=
  @OAI.NumberTheory.Transcendence.Betti.TracePurity.assemblyStep
    (@part077)

private theorem part079 :
    OAI.NumberTheory.Transcendence.Betti.SupportProducts :=
  @OAI.NumberTheory.Transcendence.Betti.SupportProducts.assemblyStep

private theorem part080 :
    OAI.NumberTheory.Transcendence.Betti.Poincare :=
  @OAI.NumberTheory.Transcendence.Betti.Poincare.assemblyStep
    (@part078)
    (@part077)
    (@part079)

private theorem part081 :
    OAI.NumberTheory.Transcendence.Betti.PDContract :=
  @OAI.NumberTheory.Transcendence.Betti.PDContract.assemblyStep
    (@part080)
    (@part017)

private theorem part082 :
    OAI.NumberTheory.Transcendence.Betti.ProjectiveRanks :=
  @OAI.NumberTheory.Transcendence.Betti.ProjectiveRanks.assemblyStep
    (@part081)

private theorem part083 :
    OAI.NumberTheory.Transcendence.Betti.PolarFromWeil :=
  @OAI.NumberTheory.Transcendence.Betti.PolarFromWeil.assemblyStep
    (@part076)
    (@part025)
    (@part082)

theorem hodgePolar :
    OAI.NumberTheory.Transcendence.MumfordTate.HodgePolar :=
  @OAI.NumberTheory.Transcendence.MumfordTate.HodgePolar.assemblyStep
    (@part029)
    (@part075)
    (@part002)
    (@part017)
    (@part034)
    (@part083)
    (@part082)

private theorem part085.{«u»} :
    OAI.NumberTheory.Transcendence.EtCechDescent.{«u»} :=
  @OAI.NumberTheory.Transcendence.Et.Direct.assemblyStepCech.{«u»}
    (@part051.{«u»})
    (@part044.{«u»})

private theorem part086 :
    OAI.NumberTheory.Transcendence.RZ.Rigidity :=
  @OAI.NumberTheory.Transcendence.RZ.Rigidity.assemblyStep
    (@part018.{0, 0})
    (@part043.{0, 0, 0, 0, 0})

private theorem part087 :
    OAI.NumberTheory.Transcendence.Deep.PrimitiveComparison :=
  @OAI.NumberTheory.Transcendence.Deep.PrimitiveComparison.assemblyStep
    (@part043.{(0+1), 0, (0+1), 0, 0})
    (@part085.{0})
    (@part052.{0})
    (@part086)

private theorem part088 :
    OAI.NumberTheory.Transcendence.Deep.ValCompactness :=
  @OAI.NumberTheory.Transcendence.Deep.ValCompactness.assemblyStep

private theorem part089.{«u»} :
    OAI.NumberTheory.Transcendence.Tray.Poincare.{«u»} :=
  @OAI.NumberTheory.Transcendence.Tray.Poincare.assemblyStep.{«u»}

private theorem part090 :
    OAI.NumberTheory.Transcendence.EtFinite :=
  @OAI.NumberTheory.Transcendence.EtFinite.assemblyStep
    (@part032.{0})
    (@part042)
    (@part043.{(0+1), (0+1), 0, 0, 0})
    (@part069)
    (@part024)
    (@part025)

private theorem part091.{«u», «v»} :
    OAI.NumberTheory.Transcendence.Deep.PM.Primitive.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.Deep.PM.Primitive.assemblyStep.{«u», «v»}
    (@part087)
    (@part088)
    (@part043.{(0+1), (0+1), 0, 0, 0})
    (@part089.{0})
    (@part090)

private theorem part092.{«b», «u», «v», «u'», «v'», «r»} :
    OAI.NumberTheory.Transcendence.Tray.U.ConstLocality.{«b», «u», «v», «u'», «v'», «r»} :=
  @OAI.NumberTheory.Transcendence.Tray.U.ConstLocality.assemblyStep.{«b», «u», «v», «u'», «v'», «r»}
    (@part089.{(max (max «b» «u») «v»)})
    (@part089.{(max (max «b» «u'») «v'»)})

private theorem part093 :
    OAI.NumberTheory.Transcendence.Deep.Period.RightOK :=
  @OAI.NumberTheory.Transcendence.Deep.Period.RightOK.assemblyStep
    (@part091.{(0+1), 0})
    (@part088)
    (@part043.{(0+1), (0+1), 0, 0, 0})
    (@part092.{0, 0, 0, 0, 0, 0})
    (@part020)
    (@part022)

private theorem part094 :
    OAI.NumberTheory.Transcendence.Deep.Period.TateCalculation :=
  @OAI.NumberTheory.Transcendence.Deep.Period.TateCalculation.assemblyStep

private theorem part095.{«vJ», «vC», «uJ», «uC», «u»} :
    OAI.NumberTheory.Transcendence.Cube.PunchIso.{«vJ», «vC», «uJ», «uC», «u»} :=
  @OAI.NumberTheory.Transcendence.Cube.PunchIso.assemblyStep.{«vJ», «vC», «uJ», «uC», «u»}

private theorem part096 :
    OAI.NumberTheory.Transcendence.Refine.RHBound :=
  @OAI.NumberTheory.Transcendence.Refine.RHBound.assemblyStep
    (@part019)
    (@part020)

private theorem part097 :
    OAI.NumberTheory.Transcendence.Refine.SmoothAffineResolution :=
  @OAI.NumberTheory.Transcendence.Refine.SmoothAffineResolution.assemblyStep
    (@part095.{0, 0, 0, (0+1), 0})
    (@part096)
    (@part013)
    (@part021)
    (@part020)

private theorem part098 :
    OAI.NumberTheory.Transcendence.Cell.KunB :=
  @OAI.NumberTheory.Transcendence.Cell.KunB.assemblyStep
    (@part017)

private theorem part099 :
    OAI.NumberTheory.Transcendence.PureRigidity :=
  @OAI.NumberTheory.Transcendence.PureRigidity.assemblyStep
    (@part017)
    (@part080)
    (@part098)
    (@part025)

private theorem part100 :
    OAI.NumberTheory.Transcendence.GaugeRigidity :=
  @OAI.NumberTheory.Transcendence.GaugeRigidity.assemblyStep
    (@part025)
    (@part097)
    (@part099)

private theorem part101 :
    OAI.NumberTheory.Transcendence.Deep.PP.Strengthening :=
  @OAI.NumberTheory.Transcendence.Deep.PP.Strengthening.assemblyStep
    (@part070)
    (@part029)
    (@part036)
    (@part100)

theorem absoluteComparison :
    OAI.NumberTheory.Transcendence.Deep.AbsoluteComparison :=
  @OAI.NumberTheory.Transcendence.Deep.AbsoluteComparison.assemblyStep
    (@part091.{(0+1), 0})
    (@part090)
    (@part093)
    (@part089.{0})
    (@part012)
    (@part094)
    (@part101)

theorem periodBC :
    OAI.NumberTheory.Transcendence.Cell.Frames.PeriodBC :=
  @OAI.NumberTheory.Transcendence.Cell.Frames.PeriodBC.assemblyStep
    (@part026)

theorem extraction :
    OAI.NumberTheory.Transcendence.Geo.Extraction :=
  @OAI.NumberTheory.Transcendence.Geo.Extraction.assemblyStep
    (@part013)
    (@part021)
    (@part036)
    (@part028)

private theorem part105 :
    OAI.NumberTheory.Transcendence.Cell.Frames.Existence :=
  @OAI.NumberTheory.Transcendence.Cell.Frames.Existence.assemblyStep
    (@periodBC)
    (@part025)

private theorem part106 :
    OAI.NumberTheory.Transcendence.Cube.BettiPair :=
  @OAI.NumberTheory.Transcendence.Cube.BettiPair.assemblyStep
    (@part019)
    (@part020)

private theorem part107 :
    OAI.NumberTheory.Transcendence.TopAffine.WeakJouanolou :=
  @OAI.NumberTheory.Transcendence.TopAffine.WeakJouanolou.assemblyStep

private theorem part108 :
    OAI.NumberTheory.Transcendence.TopAffine.AmbientReduction :=
  @OAI.NumberTheory.Transcendence.TopAffine.AmbientReduction.assemblyStep
    (@part019)

private theorem part109 :
    OAI.NumberTheory.Transcendence.TopAffine.MarkedReduction :=
  @OAI.NumberTheory.Transcendence.TopAffine.MarkedReduction.assemblyStep
    (@part013)
    (@part019)
    (@part107)
    (@part108)

private theorem part110 :
    OAI.NumberTheory.Transcendence.TopAffine.SuspensionModel :=
  @OAI.NumberTheory.Transcendence.TopAffine.SuspensionModel.assemblyStep

private theorem part111 :
    OAI.NumberTheory.Transcendence.TopAffine.SuspensionSpan :=
  @OAI.NumberTheory.Transcendence.TopAffine.SuspensionSpan.assemblyStep
    (@part016)
    (@part019)

private theorem part112 :
    OAI.NumberTheory.Transcendence.TopAffine.SuspensionTransfer :=
  @OAI.NumberTheory.Transcendence.TopAffine.SuspensionTransfer.assemblyStep
    (@part111)

private theorem part113 :
    OAI.NumberTheory.Transcendence.TopAffine.PairInduction :=
  @OAI.NumberTheory.Transcendence.TopAffine.PairInduction.assemblyStep
    (@part109)
    (@part110)
    (@part112)

private theorem part114 :
    OAI.NumberTheory.Transcendence.WeakLefschetz.Affine :=
  @OAI.NumberTheory.Transcendence.WeakLefschetz.Affine.assemblyStep
    (@part026)

private theorem part115 :
    OAI.NumberTheory.Transcendence.TopAffine.Padding :=
  @OAI.NumberTheory.Transcendence.TopAffine.Padding.assemblyStep
    (@part025)
    (@part098)
    (@part112)
    (@part110)
    (@part114)

private theorem part116 :
    OAI.NumberTheory.Transcendence.TopAffine.Detection :=
  @OAI.NumberTheory.Transcendence.TopAffine.Detection.assemblyStep
    (@part015)
    (@part016)
    (@part025)

private theorem part117 :
    OAI.NumberTheory.Transcendence.TopAffine.ThinPull :=
  @OAI.NumberTheory.Transcendence.TopAffine.ThinPull.assemblyStep
    (@part026)

private theorem part118 :
    OAI.NumberTheory.Transcendence.TopAffine.CellCover :=
  @OAI.NumberTheory.Transcendence.TopAffine.CellCover.assemblyStep
    (@part097)
    (@part116)
    (@part117)

private theorem part119 :
    OAI.NumberTheory.Transcendence.TopAffine.GaugePD :=
  @OAI.NumberTheory.Transcendence.TopAffine.GaugePD.assemblyStep
    (@part017)
    (@part080)
    (@part098)
    (@part025)

private theorem part120 :
    OAI.NumberTheory.Transcendence.TopAffine.AllReachable :=
  @OAI.NumberTheory.Transcendence.TopAffine.AllReachable.assemblyStep
    (@part025)
    (@part098)
    (@part013)
    (@part113)
    (@part115)
    (@part118)
    (@part119)

private theorem part121 :
    OAI.NumberTheory.Transcendence.TopAffine.ReachableProper :=
  @OAI.NumberTheory.Transcendence.TopAffine.ReachableProper.assemblyStep
    (@part013)
    (@part119)
    (@part120)

private theorem part122 :
    OAI.NumberTheory.Transcendence.MumfordTate.FrameRule.Reduction :=
  @OAI.NumberTheory.Transcendence.MumfordTate.FrameRule.Reduction.assemblyStep
    (@part105)
    (@part106)
    (@part120)
    (@part121)

private theorem part123 :
    OAI.NumberTheory.Transcendence.MumfordTate.RealGeometryTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.RealGeometryTheorem.assemblyStep
    (@sysTheory)
    (@part032.{0})
    (@part122)
    (@part029)
    (@hodgePolar)

private theorem part124 :
    OAI.NumberTheory.Transcendence.Deep.Crys.AdicSpec :=
  @OAI.NumberTheory.Transcendence.Deep.Crys.assemblyStep_complete
    (@part008)

private theorem part125 :
    OAI.NumberTheory.Transcendence.Deep.Weil.TraceFormula :=
  @OAI.NumberTheory.Transcendence.Deep.Weil.TraceFormula.assemblyStep

private theorem part126 :
    OAI.NumberTheory.Transcendence.Deep.Weil.Pencil.NodeResolution :=
  @OAI.NumberTheory.Transcendence.Deep.Weil.Pencil.NodeResolution.assemblyStep

private theorem part127 :
    OAI.NumberTheory.Transcendence.Deep.Weil.Pencil.Geometry :=
  @OAI.NumberTheory.Transcendence.Deep.Weil.Pencil.Geometry.assemblyStep
    (@part126)

private theorem part128 :
    OAI.NumberTheory.Transcendence.Deep.Weil.ComplexBetti.Bounded :=
  @OAI.NumberTheory.Transcendence.Deep.Weil.ComplexBetti.Bounded.assemblyStep
    (@part017)

private theorem part129 :
    OAI.NumberTheory.Transcendence.Betti.CupPD :=
  @OAI.NumberTheory.Transcendence.Betti.CupPD.assemblyStep
    (@part080)
    (@part017)

private theorem part130 :
    OAI.NumberTheory.Transcendence.WeakLefschetz.Compact :=
  @OAI.NumberTheory.Transcendence.WeakLefschetz.Compact.assemblyStep
    (@part080)
    (@part017)
    (@part114)

private theorem part131 :
    OAI.NumberTheory.Transcendence.Betti.ProjectiveLefschetz :=
  @OAI.NumberTheory.Transcendence.Betti.ProjectiveLefschetz.assemblyStep
    (@part076)

private theorem part132 :
    OAI.NumberTheory.Transcendence.Deep.Weil.Weights :=
  @OAI.NumberTheory.Transcendence.Deep.Weil.Weights.assemblyStep
    (@part029)

private theorem part133 :
    OAI.NumberTheory.Transcendence.Deep.Weil.LocalPurity :=
  @OAI.NumberTheory.Transcendence.Deep.Weil.LocalPurity.assemblyStep
    (@part125)
    (@part127)
    (@part025)
    (@part128)
    (@part019)
    (@part098)
    (@part129)
    (@part082)
    (@part130)
    (@part131)
    (@part132)

private theorem part134 :
    OAI.NumberTheory.Transcendence.Deep.Weil.CPurity :=
  @OAI.NumberTheory.Transcendence.Deep.Weil.CPurity.assemblyStep
    (@part026)
    (@part133)

private theorem part135 :
    OAI.NumberTheory.Transcendence.Deep.PP.ModelAbsolute :=
  @OAI.NumberTheory.Transcendence.Deep.PP.assemblyStep_absolute
    (@part089.{0})
    (@part091.{0, 0})
    (@part124)
    (@part008)
    (@part023)
    (@part134)

private theorem part136 :
    OAI.NumberTheory.Transcendence.Deep.PP.ModelCrystalline :=
  @OAI.NumberTheory.Transcendence.Deep.PP.assemblyStep_crystalline
    (@part135)

private theorem part137 :
    OAI.NumberTheory.Transcendence.Betti.AnalyticMoves :=
  @OAI.NumberTheory.Transcendence.Betti.AnalyticMoves.assemblyStep

private theorem part138 :
    OAI.NumberTheory.Transcendence.Betti.StiffTopology :=
  @OAI.NumberTheory.Transcendence.Betti.StiffTopology.assemblyStep

private theorem part139 :
    OAI.NumberTheory.Transcendence.Betti.StiffGeometry :=
  @OAI.NumberTheory.Transcendence.Betti.StiffGeometry.assemblyStep
    (@part137)
    (@part138)

private theorem part140 :
    OAI.NumberTheory.Transcendence.NcfSiteFacts :=
  @OAI.NumberTheory.Transcendence.NcfSiteFacts.assemblyStep

private theorem part141 :
    OAI.NumberTheory.Transcendence.LogFam.CohFacts :=
  @OAI.NumberTheory.Transcendence.LogFam.CohFacts.assemblyStep
    (@part008)

private theorem part142 :
    OAI.NumberTheory.Transcendence.NcfFacts :=
  @OAI.NumberTheory.Transcendence.NcfFacts.assemblyStep
    (@part140)
    (@part141)

private theorem part143 :
    OAI.NumberTheory.Transcendence.LogFam.DiskTheorem :=
  @OAI.NumberTheory.Transcendence.LogFam.DiskTheorem.assemblyStep
    (@part017)
    (@part010)

private theorem part144 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.ArchMarker :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.ArchMarker.assemblyStep
    (@part142)
    (@part017)
    (@part143)

private theorem part145 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.CenterExcision :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.CenterExcision.assemblyStep

private theorem part146.{«b», «u», «v»} :
    OAI.NumberTheory.Transcendence.Tray.U.GrFinite.{«b», «u», «v»} :=
  @OAI.NumberTheory.Transcendence.Tray.U.GrFinite.assemblyStep.{«b», «u», «v»}
    (@part089.{(max (max «b» «u») «v»)})

private theorem part147.{«b», «u», «v», «u'», «v'»} :
    OAI.NumberTheory.Transcendence.Tray.U.GrLocality.{«b», «u», «v», «u'», «v'»} :=
  @OAI.NumberTheory.Transcendence.Tray.U.GrLocality.assemblyStep.{«b», «u», «v», «u'», «v'»}
    (@part089.{(max (max «b» «u») «v»)})
    (@part089.{(max (max «b» «u'») «v'»)})

private theorem part148 :
    OAI.NumberTheory.Transcendence.Deep.SchemeU.Facts :=
  @OAI.NumberTheory.Transcendence.Deep.SchemeU.Facts.assemblyStep
    (@part146.{0, 0, 0})
    (@part147.{0, 0, 0, 0, 0})
    (@part007.{0})

private theorem part149 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.MarkerDenom :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.MarkerDenom.assemblyStep
    (@part145)
    (@part142)
    (@part148)

private theorem part150 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.ArchReady :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.ArchReady.assemblyStep
    (@part026)
    (@part142)
    (@part144)
    (@part149)
    (@part143)
    (@part031)
    (@part105)

private theorem part151.{«u»} :
    OAI.NumberTheory.Transcendence.EtCellPBC.{«u»} :=
  @OAI.NumberTheory.Transcendence.EtCellPBC.assemblyStep.{«u»}
    (@part051.{«u»})
    (@part071.{«u»})

private theorem part152 :
    OAI.NumberTheory.Transcendence.EtLineLocalSurj :=
  @OAI.NumberTheory.Transcendence.EtLineLocalSurj.assemblyStep
    (@part045.{(0+1)})
    (@part051.{0})
    (@part051.{(0+1)})
    (@part044.{0})
    (@part056)

private theorem part153 :
    OAI.NumberTheory.Transcendence.SmoothGeneric :=
  @OAI.NumberTheory.Transcendence.SmoothGeneric.assemblyStep
    (@part044.{0})
    (@part152)

private theorem part154 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.BeaconSpread :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.BeaconSpread.assemblyStep

private theorem part155 :
    OAI.NumberTheory.Transcendence.Curves.Cover.Clopen :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assemblyStep

private theorem part156 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.Stage.EtScalarMarker :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.Stage.EtScalarMarker.assemblyStep
    (@part017)
    (@part053)
    (@part151.{0})
    (@part024)
    (@part145)

private theorem part157 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.Stage.GaussProjection :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.Stage.GaussProjection.assemblyStep
    (@part151.{0})

private theorem part158 :
    OAI.NumberTheory.Transcendence.MeasureET.EtTransport :=
  @OAI.NumberTheory.Transcendence.MeasureET.EtTransport.assemblyStep
    (@part151.{0})
    (@part153)
    (@part154)
    (@part070)
    (@part155)
    (@part156)
    (@part157)

private theorem part159 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.EtReady :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.EtReady.assemblyStep
    (@part070)
    (@part105)
    (@part031)
    (@part158)

private theorem part160 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.BubbleTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.BubbleTheorem.assemblyStep

private theorem part161 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.LineGeometry.Existence :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.assemblyStepLine

private theorem part162 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.Beacon.RescaleTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.Beacon.RescaleTheorem.assemblyStep

private theorem part163 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily.Curve.FortificationBig :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily.Curve.assemblyStepBig
    (@part162)

private theorem part164 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.TameGeometryBig :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.TameGeometryBig.assemblyStep
    (@part058)
    (@part137)
    (@part160)
    (@part161)
    (@part013)
    (@part163)

private theorem part165 :
    OAI.NumberTheory.Transcendence.QC.PSpaceCohom :=
  @OAI.NumberTheory.Transcendence.QC.PSpaceCohom.assemblyStep

private theorem part166 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.Survival :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.Survival.assemblyStep
    (@part017)
    (@part165)
    (@part010)

private theorem part167 :
    OAI.NumberTheory.Transcendence.Betti.RichRestriction :=
  @OAI.NumberTheory.Transcendence.Betti.RichRestriction.assemblyStep
    (@hodgePolar)
    (@part025)

private theorem part168 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.FarmEngine :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.FarmEngine.assemblyStep
    (@part025)
    (@part017)
    (@part080)
    (@part098)
    (@part106)
    (@part166)
    (@part167)
    (@part114)

private theorem part169 :
    OAI.NumberTheory.Transcendence.WeakLefschetz.Boundary :=
  @OAI.NumberTheory.Transcendence.WeakLefschetz.Boundary.assemblyStep
    (@part077)
    (@part017)
    (@part130)

private theorem part170 :
    OAI.NumberTheory.Transcendence.WeakLefschetz.StrongSlice :=
  @OAI.NumberTheory.Transcendence.WeakLefschetz.StrongSlice.assemblyStep
    (@part013)
    (@part169)

private theorem part171 :
    OAI.NumberTheory.Transcendence.WeakLefschetz.Slice :=
  @OAI.NumberTheory.Transcendence.WeakLefschetz.Slice.assemblyStep
    (@part170)

private theorem part172 :
    OAI.NumberTheory.Transcendence.TopAffine :=
  @OAI.NumberTheory.Transcendence.TopAffine.assemblyStep
    (@part025)
    (@part098)
    (@part013)
    (@part114)
    (@part171)
    (@part115)
    (@part120)

private theorem part173 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.PreExistence :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.PreExistence.assemblyStep
    (@part164)
    (@part168)
    (@part172)

private theorem part174 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.SkeletonReady :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.SkeletonReady.assemblyStep
    (@part026)
    (@part070)
    (@part150)
    (@part159)
    (@part173)

private theorem part175 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.SkeletonActual :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.SkeletonActual.assemblyStep
    (@sysTheory)
    (@part174)

private theorem part176 :
    OAI.NumberTheory.Transcendence.Deep.Rel.Reader :=
  @OAI.NumberTheory.Transcendence.Deep.Rel.Reader.assemblyStep
    (@part051.{(0+1)})
    (@part157)
    (@part151.{0})
    (@part145)
    (@part142)
    (@part148)

private theorem part177.{«u»} :
    OAI.NumberTheory.Transcendence.Spread.Approximation.{«u»} :=
  @OAI.NumberTheory.Transcendence.Spread.Approximation.assemblyStep.{«u»}

private theorem part178.{«u», «v», «w»} :
    OAI.NumberTheory.Transcendence.Deep.ValCellDescent.{«u», «v», «w»} :=
  @OAI.NumberTheory.Transcendence.Deep.ValCellDescent.assemblyStep.{«u», «v», «w»}
    (@part088)
    (@part177.{0})
    (@part043.{(0+1), (0+1), 0, «w», «w»})

private theorem part179 :
    OAI.NumberTheory.Transcendence.Deep.Rel.FullVertical :=
  @OAI.NumberTheory.Transcendence.Deep.Rel.FullVertical.assemblyStep
    (@part148)
    (@part089.{0})
    (@part142)
    (@part176)
    (@part091.{0, 0})
    (@part178.{0, 0, 0})
    (@part071.{0})

private theorem part180 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.MeasuredB :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.MeasuredB.assemblyStep
    (@part139)
    (@part175)
    (@part149)
    (@part179)

private theorem part181 :
    OAI.NumberTheory.Transcendence.MumfordTate.F.KitClaim :=
  @OAI.NumberTheory.Transcendence.MumfordTate.F.KitClaim.assemblyStep

private theorem part182 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.MarkerSpread :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.MarkerSpread.assemblyStep
    (@part142)
    (@part141)
    (@part145)
    (@part154)

private theorem part183 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.FrobeniusBridge :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.assemblyStep_relativeFrob
    (@part182)
    (@part124)

private theorem part184 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.FullFrobenius :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.FullFrobenius.assemblyStep
    (@part183)
    (@part136)

private theorem part185 :
    OAI.NumberTheory.Transcendence.MumfordTate.M.MeasuredF :=
  @OAI.NumberTheory.Transcendence.MumfordTate.M.MeasuredF.assemblyStep
    (@part139)
    (@part175)
    (@part181)
    (@part184)

private theorem part186 :
    OAI.NumberTheory.Transcendence.MumfordTate.G.ModelReady :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.ModelReady.assemblyStep
    (@part123)
    (@part136)
    (@part180)
    (@part185)

private theorem part187 :
    OAI.NumberTheory.Transcendence.MumfordTate.G.RealGeoTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.RealGeoTheorem.assemblyStep

private theorem part188 :
    OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assemblyStep

private theorem part189 :
    OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assemblyStep
    (@part188)

private theorem part190 :
    OAI.NumberTheory.Transcendence.Curves.RCost.DetCost :=
  @OAI.NumberTheory.Transcendence.Curves.RCost.Short.assemblyStepHeight
    (@part189)

private theorem part191.{«u», «v»} :
    OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assemblyStep.{«u», «v»}

private theorem part192 :
    OAI.NumberTheory.Transcendence.Curves.RCost.Standard :=
  @OAI.NumberTheory.Transcendence.Curves.RCost.Standard.assemblyStep
    (@part188)
    (@part189)
    (@part190)
    (@part191.{0, 0})

private theorem part193 :
    OAI.NumberTheory.Transcendence.Deep.VerticalPoles :=
  @OAI.NumberTheory.Transcendence.Deep.VerticalPoles.assemblyStep
    (@part192)

private theorem part194 :
    OAI.NumberTheory.Transcendence.RZ.Constant :=
  @OAI.NumberTheory.Transcendence.RZ.Constant.assemblyStep
    (@part086)

private theorem part195 :
    OAI.NumberTheory.Transcendence.RZ.Elementary :=
  @OAI.NumberTheory.Transcendence.RZ.Elementary.assemblyStep
    (@part194)

private theorem part196 :
    OAI.NumberTheory.Transcendence.Deep.PX.Jumps :=
  @OAI.NumberTheory.Transcendence.Deep.PX.Jumps.assemblyStep
    (@part195)

private theorem part197 :
    OAI.NumberTheory.Transcendence.MumfordTate.B.ServiceTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.B.ServiceTheorem.assemblyStep

private theorem part198 :
    OAI.NumberTheory.Transcendence.MumfordTate.B.LetterTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.B.LetterTheorem.assemblyStep

private theorem part199 :
    OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assemblyStep

private theorem part200 :
    OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assemblyStep
    (@part199)

private theorem part201 :
    OAI.NumberTheory.Transcendence.Curves.Kernel.ModerateClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.ModerateClaim.assemblyStep

private theorem part202 :
    OAI.NumberTheory.Transcendence.MumfordTate.L.JetTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.L.JetTheorem.assemblyStep
    (@part199)
    (@part200)
    (@part201)

private theorem part203 :
    OAI.NumberTheory.Transcendence.Compiler.HasRecipes :=
  @OAI.NumberTheory.Transcendence.Compiler.HasRecipes.assemblyStep

private theorem part204 :
    OAI.NumberTheory.Transcendence.MumfordTate.L.SlotTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.L.SlotTheorem.assemblyStep
    (@part202)
    (@part199)
    (@part203)

private theorem part205 :
    OAI.NumberTheory.Transcendence.Arith.TransferLaws :=
  @OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep

private theorem part206 :
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry :=
  @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep

private theorem part207 :
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults :=
  @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep

private theorem part208 :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep

private theorem part209 :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assemblyStep

private theorem part210 :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assemblyStep

private theorem part211 :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assemblyStep
    (@part210)

private theorem part212 :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assemblyStep

private theorem part213 :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep

private theorem part214 :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assemblyStep

private theorem part215 :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep
    (@part211)
    (@part212)
    (@part213)
    (@part214)

private theorem part216 :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assemblyStep

private theorem part217 :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assemblyStep
    (@part216)

private theorem part218 :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep
    (@part213)
    (@part217)

private theorem part219 :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.assemblyStep

private theorem part220 :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assemblyStep
    (@part208)
    (@part209)
    (@part215)
    (@part218)
    (@part219)

private theorem part221 :
    OAI.NumberTheory.Transcendence.Tensor.BlockObstruction :=
  @OAI.NumberTheory.Transcendence.Tensor.Tropical.assemblyStepBlock
    (@part206)
    (@part207)
    (@part220)

private theorem part222 :
    OAI.NumberTheory.Transcendence.Tensor.RobustPrice :=
  @OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assemblyStep
    (@part221)

private theorem part223 :
    OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity :=
  @OAI.NumberTheory.Transcendence.Tensor.Dual.LaurentMultiplicity.assemblyStep
    (@part205)
    (@part222)

private theorem part224 :
    OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore :=
  @OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorCore.assemblyStep
    (@part223)

private theorem part225 :
    OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong :=
  @OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorStrong.assemblyStep
    (@part224)

private theorem part226 :
    OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple :=
  @OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple.assemblyStep
    (@part225)

private theorem part227 :
    OAI.NumberTheory.Transcendence.Compiler.Principle :=
  @OAI.NumberTheory.Transcendence.Compiler.Principle.assemblyStep
    (@part226)

private theorem part228 :
    OAI.NumberTheory.Transcendence.Compiler.Slots.PackingPrinciple :=
  @OAI.NumberTheory.Transcendence.Compiler.Slots.PackingPrinciple.assemblyStep
    (@part227)

private theorem part229 :
    OAI.NumberTheory.Transcendence.MumfordTate.L.ComplexityTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.L.ComplexityTheorem.assemblyStep
    (@part199)

private theorem part230 :
    OAI.NumberTheory.Transcendence.MumfordTate.L.Trigger.Claim :=
  @OAI.NumberTheory.Transcendence.MumfordTate.L.Trigger.Claim.assemblyStep
    (@part204)
    (@part228)
    (@part229)

private theorem part231 :
    OAI.NumberTheory.Transcendence.MumfordTate.L.MatricesTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.L.MatricesTheorem.assemblyStep

private theorem part232 :
    OAI.NumberTheory.Transcendence.MumfordTate.L.WholeTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.L.WholeTheorem.assemblyStep
    (@part188)
    (@part231)

private theorem part233 :
    OAI.NumberTheory.Transcendence.MumfordTate.B.HeightEstimate :=
  @OAI.NumberTheory.Transcendence.MumfordTate.B.HeightEstimate.assemblyStep
    (@part231)
    (@part188)

private theorem part234.{«u», «v»} :
    OAI.NumberTheory.Transcendence.Arith.Clip.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.Arith.Clip.assemblyStep.{«u», «v»}

private theorem part235 :
    OAI.NumberTheory.Transcendence.Curves.RCost.Supply :=
  @OAI.NumberTheory.Transcendence.Curves.RCost.Supply.assemblyStep
    (@part188)
    (@part234.{0, 0})

private theorem part236 :
    OAI.NumberTheory.Transcendence.MumfordTate.B.PacketImpossible :=
  @OAI.NumberTheory.Transcendence.MumfordTate.B.PacketImpossible.assemblyStep
    (@part230)
    (@part232)
    (@part233)
    (@part235)

private theorem part237 :
    OAI.NumberTheory.Transcendence.MumfordTate.B.Dispatch :=
  @OAI.NumberTheory.Transcendence.MumfordTate.B.Dispatch.assemblyStep
    (@part197)
    (@part198)
    (@part236)

private theorem part238 :
    OAI.NumberTheory.Transcendence.MumfordTate.B.Preface :=
  @OAI.NumberTheory.Transcendence.MumfordTate.B.Preface.assemblyStep

private theorem part239 :
    OAI.NumberTheory.Transcendence.MumfordTate.B.Fixed :=
  @OAI.NumberTheory.Transcendence.MumfordTate.B.Fixed.assemblyStep
    (@part193)
    (@part196)
    (@part237)
    (@part238)

private theorem part240 :
    OAI.NumberTheory.Transcendence.MumfordTate.L.BlockTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.L.BlockTheorem.assemblyStep
    (@part232)
    (@part231)

private theorem part241 :
    OAI.NumberTheory.Transcendence.MumfordTate.L.Arch.Claim :=
  @OAI.NumberTheory.Transcendence.MumfordTate.L.Arch.Claim.assemblyStep
    (@part228)
    (@part240)
    (@part204)

private theorem part242 :
    OAI.NumberTheory.Transcendence.MumfordTate.E.MeasuredMotion :=
  @OAI.NumberTheory.Transcendence.MumfordTate.E.MeasuredMotion.assemblyStep
    (@part241)
    (@part229)

private theorem part243 :
    OAI.NumberTheory.Transcendence.MumfordTate.D.Claim :=
  @OAI.NumberTheory.Transcendence.MumfordTate.D.Claim.assemblyStep
    (@part229)
    (@part242)
    (@part241)

private theorem part244 :
    OAI.NumberTheory.Transcendence.MumfordTate.E.MeasuredOrbit :=
  @OAI.NumberTheory.Transcendence.MumfordTate.E.MeasuredOrbit.assemblyStep
    (@part241)
    (@part229)

private theorem part245 :
    OAI.NumberTheory.Transcendence.MumfordTate.E.EtOrbitTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.E.EtOrbitTheorem.assemblyStep
    (@part244)

private theorem part246 :
    OAI.NumberTheory.Transcendence.MumfordTate.E.CommonTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.E.CommonTheorem.assemblyStep
    (@part245)

private theorem part247 :
    OAI.NumberTheory.Transcendence.MumfordTate.F.LocalFacts :=
  @OAI.NumberTheory.Transcendence.MumfordTate.F.LocalFacts.assemblyStep

private theorem part248 :
    OAI.NumberTheory.Transcendence.MumfordTate.L.StretchTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.L.Stretch.assemblyStep

private theorem part249 :
    OAI.NumberTheory.Transcendence.MumfordTate.F.Stretch :=
  @OAI.NumberTheory.Transcendence.MumfordTate.F.Stretch.assemblyStep
    (@part231)
    (@part248)

private theorem part250 :
    OAI.NumberTheory.Transcendence.MumfordTate.F.Sensor :=
  @OAI.NumberTheory.Transcendence.MumfordTate.F.Sensor.assemblyStep
    (@part228)
    (@part229)
    (@part240)
    (@part204)
    (@part249)

private theorem part251 :
    OAI.NumberTheory.Transcendence.MumfordTate.F.Theorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.F.Theorem.assemblyStep
    (@part247)
    (@part250)

private theorem part252 :
    OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedInputs :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedInputs.assemblyStep
    (@part187)
    (@part239)
    (@part243)
    (@part246)
    (@part251)

private theorem part253 :
    OAI.NumberTheory.Transcendence.MumfordTate.G.CoreHodge :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.CoreHodge.assemblyStep

private theorem part254 :
    OAI.NumberTheory.Transcendence.Groups.Chevalley :=
  @OAI.NumberTheory.Transcendence.Groups.assemblyStepChevalley

private theorem part255.{«u»} :
    OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory.{«u»} :=
  @OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory.{«u»}

private theorem part256 :
    OAI.NumberTheory.Transcendence.Arith.CFT.NormBound :=
  @OAI.NumberTheory.Transcendence.Arith.CFT.NormBound.assemblyStep

private theorem part257 :
    OAI.NumberTheory.Transcendence.Arith.CFT.UpperNorm :=
  @OAI.NumberTheory.Transcendence.Arith.CFT.UpperNorm.assemblyStep
    (@part255.{0})

private theorem part258 :
    OAI.NumberTheory.Transcendence.Arith.CFT.Descent.Counts :=
  @OAI.NumberTheory.Transcendence.Arith.CFT.Descent.Counts.assemblyStep
    (@part256)
    (@part257)

private theorem part259 :
    OAI.NumberTheory.Transcendence.Arith.CFT.CycloAux :=
  @OAI.NumberTheory.Transcendence.Arith.CFT.CycloAux.assemblyStep

private theorem part260 :
    OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity :=
  @OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity.assemblyStep
    (@part258)
    (@part259)

private theorem part261 :
    OAI.NumberTheory.Transcendence.Arith.Local.FrobeniusDensity :=
  @OAI.NumberTheory.Transcendence.Arith.Local.FrobeniusDensity.assemblyStep
    (@part255.{0})
    (@part260)

private theorem part262 :
    OAI.NumberTheory.Transcendence.MumfordTate.G.CoreTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.CoreTheorem.assemblyStep
    (@part253)
    (@part254)
    (@structureTheory)
    (@part261)

private theorem part263 :
    OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedComparison :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedComparison.assemblyStep
    (@part252)
    (@part262)

private theorem part264 :
    OAI.NumberTheory.Transcendence.MumfordTate.G.MTInterpretation :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.MTInterpretation.assemblyStep

private theorem part265 :
    OAI.NumberTheory.Transcendence.Groups.TensorEquationTheorem :=
  @OAI.NumberTheory.Transcendence.Groups.TensorEquationTheorem.assemblyStep

private theorem part266 :
    OAI.NumberTheory.Transcendence.MumfordTate.G.ResultsTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.ResultsTheorem.assemblyStep
    (@part264)
    (@part254)
    (@structureTheory)
    (@part265)

private theorem part267 :
    OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedResults :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedResults.assemblyStep
    (@part263)
    (@part266)

private theorem part268 :
    OAI.NumberTheory.Transcendence.Arith.FiniteTransfer :=
  @OAI.NumberTheory.Transcendence.Arith.Dioph.assemblyStepFixed

private theorem part269 :
    OAI.NumberTheory.Transcendence.MumfordTate.G.HeightClaim :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.HeightClaim.assemblyStep
    (@part268)

private theorem part270 :
    OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedHeight :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedHeight.assemblyStep
    (@part263)
    (@part243)
    (@part269)

private theorem part271 :
    OAI.NumberTheory.Transcendence.MumfordTate.F.ClassTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.F.ClassTheorem.assemblyStep
    (@part254)
    (@structureTheory)

private theorem part272 :
    OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.EstablishedTheorem.assemblyStep
    (@part252)
    (@part267)
    (@part270)
    (@part271)

private theorem part273 :
    OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem.assemblyStep
    (@part186)
    (@part272)

private theorem part274 :
    OAI.NumberTheory.Transcendence.MumfordTate.ActualSystems.Theorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.ActualSystems.Theorem.assemblyStep
    (@sysTheory)
    (@part122)

private theorem part275 :
    OAI.NumberTheory.Transcendence.MumfordTate.G.TheoremG :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.TheoremG.assemblyStep
    (@absoluteComparison)
    (@part273)
    (@part274)

theorem comparison :
    OAI.NumberTheory.Transcendence.MumfordTate.G.ComparisonTheorem :=
  @OAI.NumberTheory.Transcendence.MumfordTate.G.ComparisonTheorem.assemblyStep
    (@part275)

end MRGeometry.Assembly
#print axioms MRGeometry.Assembly.structureTheory
#print axioms MRGeometry.Assembly.sysTheory
#print axioms MRGeometry.Assembly.hodgePolar
#print axioms MRGeometry.Assembly.absoluteComparison
#print axioms MRGeometry.Assembly.periodBC
#print axioms MRGeometry.Assembly.extraction
#print axioms MRGeometry.Assembly.comparison
