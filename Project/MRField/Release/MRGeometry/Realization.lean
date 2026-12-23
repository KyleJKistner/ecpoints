import MRField.Release.MRGeometry.Single
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysTheory
import MRField.Release.MRGeometry.Assembly

/-! # Closed instantiation of the comparison input -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8800
namespace MRGeometry.Single
open AlgebraicGeometry OAI.NumberTheory.Transcendence
open Groups MumfordTate Deep MRScout.Abelian
attribute [local instance] MRScout.Analytic.exponential
variable {K : IntermediateField ℚ ℂ} [NumberField K] (A : SAV.AbVar K)
    (p : ℕ) [Fact p.Prime]

theorem marked_frame {n : Type} [DecidableEq n] [Fintype n]
    (m : (group A).Mark (Sp.pt (algebraMap K ℂ)) n) (hi : m.Integral) :
    FrameFor A p m hi := by
  let : StructureTheory := Assembly.structureTheory
  let : SysTheory := Assembly.sysTheory
  let : HodgePolar := Assembly.hodgePolar
  let : AbsoluteComparison := Assembly.absoluteComparison
  let : Cell.Frames.PeriodBC := Assembly.periodBC
  let : Geo.Extraction := Assembly.extraction
  exact from_comparison A p Assembly.comparison m hi

theorem realized : Realized A p := by
  obtain ⟨m,hi⟩ := (abVar A).exists_mark_dim (Sp.pt (algebraMap K ℂ))
  exact ⟨m,hi,marked_frame A p m hi⟩

theorem uniform :
    ∃ (B : QADuality.Polarization A K) (C : ∀ b, MRField.ChangeLattice.ConstituentsAt A p b),
      ∀ b, (C b).B = B :=
  prepared A p (realized A p)

theorem constituents : Nonempty (∀ b, MRField.ChangeLattice.ConstituentsAt A p b) := by
  obtain ⟨_,C,_⟩ := uniform A p
  exact ⟨C⟩

end MRGeometry.Single
#print axioms MRGeometry.Single.marked_frame
#print axioms MRGeometry.Single.realized
#print axioms MRGeometry.Single.uniform
#print axioms MRGeometry.Single.constituents
