import MRField.Release.MRGeometry.Arch
import MRField.Release.MRGeometry.Native
import MRField.Release.MRGeometry.CharacterAction

/-! # The geometry needed for one Tate action -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 8900
set_option synthInstance.maxHeartbeats 165000
namespace MRGeometry.Single
open QADuality AlgebraicGeometry OAI.NumberTheory.Transcendence
open AGp Geo Cell Groups RSys MumfordTate Deep
open MRScout.Abelian
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize
variable {K : IntermediateField ℚ ℂ} [NumberField K] (A : SAV.AbVar K)
    (p : ℕ) [Fact p.Prime]
local notation "s" => Sp.pt (algebraMap K ℂ)

/-- A single marking, a rational Hodge chart and an equivariant basis.
The Tate comparison can be any invertible change of coordinates. -/
def FrameFor {n : Type} [DecidableEq n] [Fintype n]
    (m : (group A).Mark s n) (hi : m.Integral) : Prop :=
  ∃ (X : Sys K n) (M : MHS n),
    X.ArithmeticComparison ∧ Reductive X.group ∧
    MRScout.Realize.Chart X (group A) s M m.period ∧
    Related (QADuality.Comparison.prime p) (m.int hi) X

def Realized : Prop :=
  ∃ (m : (group A).Mark s (Fin (2 * (group A).dim))) (hi : m.Integral), FrameFor A p m hi

theorem from_comparison [StructureTheory] [RealizationKit] [HodgePolar]
    [SysFacts comparisonPP] [Frames.PeriodBC] [Geo.Extraction]
    (g : G.ComparisonTheorem) {n : Type} [DecidableEq n] [Fintype n]
    (m : (group A).Mark s n) (hi : m.Integral) : FrameFor A p m hi := by
  obtain ⟨r,hb⟩ := Arch.frame m g
  obtain ⟨M,hM⟩ := Arch.chart m r g hb
  have hc := Arch.arithmetic r g
  have hr := Arch.reductive r
  have rel := Native.related A (QADuality.Comparison.prime p) r comparisonPP (Arch.etale r g) (m.int hi)
  exact ⟨_,M,hc,hr,hM,rel⟩

theorem prepared (h : Realized A p) :
    ∃ (B : Polarization A K) (C : ∀ b, MRField.ChangeLattice.ConstituentsAt A p b),
      ∀ b, (C b).B = B := by
  obtain ⟨m,hi,X,M,hc,hr,hM,rel⟩ := h
  exact Direct.prepare hc hr hM rel

end MRGeometry.Single
#print axioms MRGeometry.Single.FrameFor
#print axioms MRGeometry.Single.Realized
#print axioms MRGeometry.Single.from_comparison
#print axioms MRGeometry.Single.prepared
