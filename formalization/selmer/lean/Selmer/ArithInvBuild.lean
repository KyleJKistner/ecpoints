import Selmer.ArithInvFree
import Selmer.ArithInvTwo
import Selmer.ArithInvPrime

/-!
# Producing the integral trace from residual arithmetic

Starting with one field-valued local invariant of value one, the local
Bockstein argument supplies a lift. Divisibility of compact boundaries
gives a normalized integral functional. Its induced maps on ordinary
integral H² satisfy the product formula. We retain the original field
value of the lifted class for subsequent comparison.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv

open Boundary ScalarRealization ScalarRealization.Compact ResidualRows Subcomplex

variable {Γ S R k : Type*} [CommRing R] [Field k] [Group Γ]
  {θ : R →+* k} {t : R} {ω : Γ →* R} {χ : Γ →* k}
  {N : Γ → Filter Γ} {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}
  {H : Conditions χ N} {K : ∀ v, Conditions (χ.comp (A.loc v)) (O v)}

theorem top_place [DecidableEq S] (v : S) (a : A.D v → A.D v → R) :
    top A θ (A.atPlace v a) = A.atPlace v (fun g h => θ (a g h)) := by
  refine Prod.ext ?_ ?_
  · funext g h i
    exact map_zero θ
  · funext w
    by_cases e : w = v
    · subst w; simp [Sites.atPlace,top]
    · simp [Sites.atPlace,top,e]
      funext g h; rfl

namespace Control
variable [Fintype S] (C : Control (A := A) θ ω H K) (D : Step θ t)
  (I : ∀ v, (K v).H2 →ₗ[k] k)
  (recip : ∀ x : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (C.cont v) x) = 0)

include D recip in
theorem construct (inj : MixedTrace.SelfInjective R)
    (v : S) (van : Vanishing (χ.comp (A.loc v)) (O v))
    (onto : Function.Surjective (I v)) :
    ∃ (T : MixedTrace.Data A ω N O) (z : MixedTrace.cycles (ω.comp (A.loc v)) (O v))
      (b : ScalarRealization.cycles (χ.comp (A.loc v)) (O v)),
      T.inv v z = 1 ∧ (∀ g h, θ (z.val g h) = b.val g h) ∧ I v ((K v).cls b) = 1 := by
  classical
  obtain ⟨c,hc⟩ := onto 1
  obtain ⟨b,rfl⟩ := (K v).cls_surjective c
  obtain ⟨z,hz⟩ := lift_cycle D
    (ω := ω.comp (A.loc v)) (χ := χ.comp (A.loc v)) (fun g => C.char (A.loc v g))
    (K v).mul (C.local_lc v) van b
  let σ := Data.ofLocal A H K C.cont I recip
  have value : σ.base (top A θ (A.atPlace v z.val)) = 1 := by
    rw [top_place,show (fun g h => θ (z.val g h)) = b.val from funext fun g => funext (hz g),
      σ.base_value]
    exact (Data.ofLocal_inv A H K C.cont I recip v b).trans hc
  obtain ⟨tr,kill,unit⟩ := C.normalized D σ.base_descends inj (A.atPlace v z.val)
    (value.trans_ne one_ne_zero)
  exact ⟨fromTrace C.cont kill (fun u => (K u).mul) C.local_lc,z,b,unit,hz,hc⟩

end Control

end Selmer.ArithInv

#print axioms Selmer.ArithInv.Control.construct
