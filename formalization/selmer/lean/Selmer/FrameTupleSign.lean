import Selmer.FrameNormTower

/-!
# The sign as an index in the zero-sum tuple
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic
open KummerPreimage KummerPreimage.Tower Primitive Additive Matrix Normalize

variable {J k E A : Type} [CommRing J] [StarRing J] [Field k] [Finite k]
  {p : ℕ} [NeZero p] {C : Cyclo.Data J k p} [AddCommGroup E]
  {Γ R : Type*} [Group Γ] [CommRing R] {ρ : R →+* k}
  {H : Γ →* AddMonoid.End E} {N : Γ → Filter Γ} (D : TateData p ρ H N)
  (comp : Complete C.π) [AddCommGroup A] [Module C.order A] (U : Augment C E A)
  (χ : Additive Γ →+ Fin p) (lc : LC₁ N (fun g => χ (ofMul g)))
  {ι : Type*} [Fintype ι] (ψ : ι → Additive Γ →+ Fin p) (t : ι → Fin p)

theorem Augment.coordinate (g : Γ) (x : A) (i : Fin p) :
    U.coord (pointTwist (U.plain D comp) χ g x) i = H g (U.coord x (i - χ (ofMul g))) := by
  rw [pointTwist_apply,U.rotate_pow,U.action_apply,Fin.cast_val_eq_self,sub_eq_add_neg]

theorem Augment.coordinate_total [DecidableEq ι]
    (a : Γ →* Matrix Two Two J) (e : (Two → J) ≃ₗ[J] (U.plain D comp).T)
    (act : ∀ g x, e (a g *ᵥ x) = (pointData (U.plain D comp) χ lc).action g (e x))
    (m : ℕ) (g : Γ)
    (x : primaryGroup ((pointData (U.plain D comp) χ lc).frameAt_compatible e a act))
    (i : Fin p) :
    let c := (pointData (U.plain D comp) χ lc).frameAt_compatible e a act
    U.coord ((geometricLayers c (atLevel C a (ν ψ) m)
      (atResidue C a)).twisted (character C.root t) g x).val i =
    H g (U.coord x.val (i - total χ ψ t (ofMul g))) := by
  exact (congrArg (fun y => U.coord y i)
    (point_total (U.plain D comp) χ lc ψ t a e act m g x)).trans
    (U.coordinate D comp (total χ ψ t) g x.val i)

end Selmer.SwitchRing.Frame.Arithmetic

#print axioms Selmer.SwitchRing.Frame.Arithmetic.Augment.coordinate_total
