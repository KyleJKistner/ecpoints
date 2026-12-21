import Selmer.FrameTate

/-!
# Cancellation in the ordinary Tate coefficient ring

The residue map guarantees that the coefficient ring is nontrivial.
Its prescribed uniformizer is regular, and every nonzero element is
a power of that uniformizer times a unit.
-/

set_option autoImplicit false
namespace Selmer.SwitchRing.Frame.Arithmetic.TateData

variable {Γ E R k : Type*} [Group Γ] [AddCommGroup E] [CommRing R] [Field k]
  {p : ℕ} {ρ : R →+* k} {H : Γ →* AddMonoid.End E} {N : Γ → Filter Γ}
  (D : TateData p ρ H N)

include D in
theorem domain : IsDomain R := by
  have cancel (a b c : R) (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
    obtain ⟨n,u,rfl⟩ := D.uniform.factor a ha
    rw [mul_assoc,mul_assoc] at h
    exact u.isUnit.mul_right_inj.mp (KummerControl.power_injective D.uniform.regular n h)
  exact {
    toNontrivial := ρ.domain_nontrivial
    mul_left_cancel_of_ne_zero := fun h e => cancel _ _ _ h e
    mul_right_cancel_of_ne_zero := fun h e => cancel _ _ _ h
      ((mul_comm _ _).trans (e.trans (mul_comm _ _))) }

end Selmer.SwitchRing.Frame.Arithmetic.TateData

#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.domain
