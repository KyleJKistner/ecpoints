import MRField.Release.MRGeometry.Realization

/-! Compatibility for the sampling entry point in the joint project.
Use this file only in place of the earlier proof with the same module name. -/
noncomputable section
set_option autoImplicit false

namespace MRGeometry.Layer
open MRField.ChangeLattice

theorem constituents {K : IntermediateField ℚ ℂ} [NumberField K]
    (A : SAV.AbVar K) (p : ℕ) [Fact p.Prime] :
    Nonempty (∀ t, ConstituentsAt A p t) :=
  MRGeometry.Single.constituents A p

end MRGeometry.Layer
#print axioms MRGeometry.Layer.constituents
