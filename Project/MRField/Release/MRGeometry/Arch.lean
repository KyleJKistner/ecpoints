import MRField.Release.MRGeometry.DeRham
import MRField.Release.ScoutAssembly
import MRField.Release.MRGeometry.Selected.ComparisonTheorem
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysBasic
import OAI.NumberTheory.Transcendence.Groups.Hodge.Dual
import OAI.NumberTheory.Transcendence.Groups.RSys.PolarRed

/-! # The comparison theorem in the exact coordinates of the host -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7800
namespace MRGeometry.Arch
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open AGp Geo Cell Module Matrix Groups RSys MumfordTate Deep
open MRScout.Abelian
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical
attribute [local instance] MRScout.Analytic.exponential
variable {K : IntermediateField ℚ ℂ} [NumberField K] {n : Type} [DecidableEq n] [Fintype n]
  {A : SAV.AbVar K}
local notation "σ" => algebraMap K ℂ
local notation "s" => Sp.pt (algebraMap K ℂ)

local instance connected (A : SAV.AbVar K) : ConnectedSpace ((group A).pt s) :=
  (abVar A).toGood.connected s

abbrev Frame (A : SAV.AbVar K) (n : Type) := (single (group A).alg).Frames σ 1 n

variable (m : (group A).Mark (Sp.pt (algebraMap K ℂ)) n)

theorem frame (g : G.ComparisonTheorem) :
    ∃ r : Frame A n, r.b = m.betti := by
  let : Frames.Existence := g.applicability.frames
  obtain ⟨d,⟨r⟩⟩ := Frames.Existence.fin (single (group A).alg) σ 1
  exact ⟨⟨m.betti,r.d.reindex (r.b.indexEquiv m.betti)⟩,rfl⟩

variable (r : Frame A n)

theorem arithmetic (g : G.ComparisonTheorem) : (r.sys comparisonPP K).dual.ArithmeticComparison :=
  (g.conclusions (r.sys comparisonPP K).dual ((g.closed.tens K).dual
    (g.applicability.cell LandsIn.val r).geometric)).results.toComparison.toArithmeticComparison

theorem etale (g : G.ComparisonTheorem) : (r.sys comparisonPP K).Etale :=
  (g.conclusions (r.sys comparisonPP K) (g.applicability.cell LandsIn.val r).geometric).results.etale

theorem reductive [StructureTheory] [RealizationKit] [HodgePolar] [SysFacts comparisonPP] :
    Reductive (r.sys comparisonPP K).dual.group := by
  have := (abVar A).smooth
  have := (abVar A).projective
  exact (sys_polarizable (pp := comparisonPP) r (nf_le_qbar K) LandsIn.val).dual.reductive

theorem chart [Geo.Comparison] [Frames.PeriodBC] [Geo.Extraction]
    (g : G.ComparisonTheorem) (hb : r.b = m.betti) :
    ∃ M, MRScout.Realize.Chart (r.sys comparisonPP K).dual (group A) s M m.period := by
  have actual := g.applicability.cell LandsIn.val r
  obtain ⟨M,hm⟩ := (g.conclusions (r.sys comparisonPP K) actual.geometric).results.mhs
  refine ⟨M.dual,hm.dual,?_,?_,Periods.rational_image m r hb (abVar A)⟩
  · rw [MHS.dual_F,sub_zero,← hm.F_eq,(actual.filtration 1).1]
    exact Periods.kernel m r hb (abVar A)
  · intro x
    constructor
    · intro hx
      obtain ⟨a,ha⟩ := m.rat.surjective ⟨x,hx⟩
      exact ⟨a,(m.period_rat a).trans (congrArg Subtype.val ha)⟩
    · rintro ⟨a,rfl⟩
      exact (m.period_rat a).symm ▸ (m.rat a).property

end MRGeometry.Arch
#print axioms MRGeometry.Arch.frame
#print axioms MRGeometry.Arch.arithmetic
#print axioms MRGeometry.Arch.etale
#print axioms MRGeometry.Arch.reductive
#print axioms MRGeometry.Arch.chart
