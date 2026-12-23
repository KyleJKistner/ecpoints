import MRField.SimpleCard
import MRField.QuotientSize

/-!
# Actual residual cocycles detected by comparison
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 940000
namespace MRField.Isogeny.Kernel
open SAV MRField Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime] {φ : GK k →* Indices p a} {hc : IsLocallyConstant φ}
  (N : Isogeny.Kernel (model A φ hc) (D A p a k) l)


abbrev residue : N.small →+ (GK k → N.Space) :=
  N.admissible.subtype.comp (N.operator.ker.subtype.comp N.compare.includeResidue)

theorem injective_value : Function.Injective N.residue := by
  intro x y he
  exact N.compare.injective_residue (Subtype.ext (Subtype.ext he))

theorem passes_all (z : N.small) : N.residue z ∈ N.admissible :=
  (N.compare.includeResidue z).val.prop

theorem killed_residue (z : N.small) (g : GK k) :
    N.parameter (N.residue z g) = 0 := by
  let w := N.compare.includeResidue z
  exact congrFun (congrArg Subtype.val (show N.operator w.val = 0 from w.prop)) g

theorem elementary (z : N.small) : p • z = 0 :=
  killed_via N.residue N.injective_value p (fun x g => N.killed_first (N.killed_residue x g)) z

theorem small_size : Nat.card N.small = p ^ N.rank :=
  size_via N.elementary

end MRField.Isogeny.Kernel
#print axioms MRField.Isogeny.Kernel.passes_all
#print axioms MRField.Isogeny.Kernel.small_size
