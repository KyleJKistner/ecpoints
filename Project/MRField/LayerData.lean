import MRField.OrbitPrecision
import MRField.Release.QAInterpLabelRule
import MRField.Release.QADualityFamily

/-! # The projection and orbit data used by one layer, independently of the sampling field -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 8100
namespace MRField.ChangeLattice
open QADuality QAInterp MRField Orbit SAV
open AlgebraicGeometry OAI.NumberTheory.Transcendence MRScout.Abelian
open scoped Classical
attribute [local instance 5000] pieceAdd pieceModule
variable {k : Type} [Field k] [NumberField k] [Algebra k ℂ]
    (A : SAV.AbVar k) (p t : ℕ) [hp : Fact p.Prime]

structure ConstituentsAt where
  B : Polarization A k
  I : Type
  [finite : Fintype I]
  elem : I → Fraction.RatRing p (AddMonoid.End (Tors A p t k))
  proj : ∀ i, Projection A B.theta B.emb (elem i)
  belongs : ∀ i, elem i ∈ generated A p t k
  total : ∑ i, elem i = 1
  orbit : ∀ u : ℕ, ∃ r, ∀ i b, Initial.enough (Coeff.pi p t) r u
    (fun g => (Choice.side proj i b).representation g)

attribute [instance] ConstituentsAt.finite
namespace ConstituentsAt
variable {A p t} (C : ConstituentsAt A p t)

abbrev pieces := Choice.side C.proj
abbrev label (m : ℕ) := Choice.label C.proj m
abbrev value (m : ℕ) := Choice.full C.proj m

theorem rule (m : ℕ) : LabelRule C.pieces (C.label m) (C.value m) m :=
  QAInterp.choice_rule C.proj C.B.positive C.belongs C.total m

def dualCost (r : ℕ) (i : C.I) :=
  MRScout.Loss.cost p t C.B.d + ((C.proj i).l + (r+1)) + (C.proj i).l

theorem common_bound (r e : ℕ) :
    ∃ q, r+1 ≤ q ∧ ∀ i, C.dualCost r i + (r+1) + e ≤ q := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i => C.dualCost r i + (r+1) + e)).bddAbove
  exact ⟨max (r+1) b,le_max_left _ _,fun i =>
    (hb (Set.mem_range_self i)).trans (le_max_right _ _)⟩

end ConstituentsAt
end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.ConstituentsAt.rule
#print axioms MRField.ChangeLattice.ConstituentsAt.common_bound
