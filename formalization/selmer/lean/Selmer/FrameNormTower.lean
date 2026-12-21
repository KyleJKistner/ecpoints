import Selmer.FrameAugmentFirst
import Selmer.FrameConvert
import Selmer.FramePointTwist
import Selmer.FrameTateWeil
import Selmer.FrameTupleOrder

/-!
# The signed twist from the ordinary point group

All division points, both first kernels and the equivariance of the
columns on the augmented group are consequences of the ordinary action.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic
open KummerPreimage Primitive Additive

variable {J k E A : Type} [CommRing J] [StarRing J] [Field k] [Finite k]
  {p : ℕ} [NeZero p] {C : Cyclo.Data J k p} [AddCommGroup E]
  {Γ R : Type*} [Group Γ] [CommRing R] {ρ : R →+* k}
  {H : Γ →* AddMonoid.End E} {N : Γ → Filter Γ} (D : TateData p ρ H N)
  (comp : Complete C.π)

namespace Augment
variable [AddCommGroup A] [Module C.order A] (U : Augment C E A)

def plain : C.Geometric (U.action H) N Two :=
  U.geometric (U.action H) H D.prime D.size comp D.divisible D.orbit (U.action_apply H) D.first

def columns : Two → (U.plain D comp).T :=
  inducedColumns (U.plain D comp) (factor C) (factor_mul C)
    D.tower D.phi U.embed D.basis

theorem first_columns (i : Two) :
    (U.columns D comp i).val 1 = ((U.plain D comp).first (Pi.single i 1)).val := by
  apply U.inj
  funext j
  unfold columns
  rw [induced_value,pow_one,D.first_basis,U.factor_apply]
  have killed : p • (D.first (Pi.single i 1)).val = 0 := by
    rw [← AddMonoid.End.natCast_apply]
    exact (D.first (Pi.single i 1)).property
  have zero : p • spike (p := p) (D.first (Pi.single i 1)).val j = 0 := by
    unfold spike
    split
    · exact killed
    · exact smul_zero _
  rw [zero,sub_zero]
  exact (U.geometric_first (U.action H) H D.prime D.size comp D.divisible D.orbit
    (U.action_apply H) D.first _ j).symm

theorem plain_columns (f : R →+* J) :
    ColumnsAgree D.basis D.action f (U.plain D comp) (U.columns D comp) 0 :=
  induced_agree (U.plain D comp) (factor C) (factor_mul C) f D.digits
    D.tower D.phi U.embed D.basis (fun g => U.equivariant (U.action H g) (H g) (U.action_apply H g))

theorem signed_columns (f : R →+* J)
    (χ : Additive Γ →+ Fin p) (lc : LC₁ N (fun g => χ (ofMul g))) :
    ColumnsAgree D.basis D.action f (pointData (U.plain D comp) χ lc) (U.columns D comp) χ :=
  columns_twist _ _ _ _ _ _ _ (U.plain_columns D comp f)

end Augment
end Selmer.SwitchRing.Frame.Arithmetic

#print axioms Selmer.SwitchRing.Frame.Arithmetic.Augment.first_columns
#print axioms Selmer.SwitchRing.Frame.Arithmetic.Augment.plain_columns
#print axioms Selmer.SwitchRing.Frame.Arithmetic.Augment.signed_columns
