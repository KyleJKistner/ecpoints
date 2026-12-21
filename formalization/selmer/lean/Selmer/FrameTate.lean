import Selmer.FrameArithmetic

/-!
# An ordinary p-division tower from the action on points

The first p-kernel has prescribed residual coordinates. The inverse
limit, its integral action and a compatible basis are constructed here.
No action of the completed ring on all geometric points is required.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic
open KummerPreimage Primitive

variable {Γ E R k : Type*} [Group Γ] [AddCommGroup E] [CommRing R] [Field k] [Finite k]

structure TateData (p : ℕ) (ρ : R →+* k) (H : Γ →* AddMonoid.End E) (N : Γ → Filter Γ) where
  prime : Irreducible p
  size : Nat.card k = p
  ker : ∀ x, ρ x = 0 ↔ (p : R) ∣ x
  uniform : Uniformizer (p : R)
  complete : Complete (p : R)
  orbit : ∀ x, LC₁ N (fun g => H g x)
  divisible : ∀ x : E, ∃ y, p • y = x
  first : (Two → k) ≃+ (p : AddMonoid.End E).ker

namespace TateData
variable {p : ℕ} {ρ : R →+* k} {H : Γ →* AddMonoid.End E} {N : Γ → Filter Γ}
  (D : TateData p ρ H N)

include D in
omit [Finite k] in
theorem char : (p : k) = 0 := by
  rw [← map_natCast ρ]
  exact (D.ker _).mpr (dvd_refl _)

include D in
theorem representatives : Function.Surjective (Int.cast : ℤ → k) := by
  have bound : Nat.card k ≤ Nat.card (Fin p) := by
    rw [D.size,Nat.card_eq_fintype_card,Fintype.card_fin]
  intro a
  obtain ⟨i,hi⟩ := ((Cyclo.cast_injective D.prime D.char).bijective_of_nat_card_le bound).2 a
  exact ⟨i.val,by rw [Int.cast_natCast]; exact hi⟩

include D in
theorem onto : Function.Surjective ρ := by
  intro a
  obtain ⟨i,rfl⟩ := D.representatives a
  exact ⟨i,map_intCast ρ i⟩

include D in
theorem digits : Digits (p : R) := by
  intro x
  obtain ⟨i,hi⟩ := D.representatives (ρ x)
  obtain ⟨y,hy⟩ := (D.ker (x-i)).mp (by rw [map_sub,map_intCast,hi,sub_self])
  exact ⟨i,y,by rw [← hy,add_sub_cancel]⟩

include D in
omit [Finite k] in
theorem reflect (i : ℤ) (h : (p : R) ∣ (i : R)) : (p : ℤ) ∣ i := by
  have hz : (i : k) = 0 := (map_intCast ρ i).symm.trans ((D.ker _).mpr h)
  have zero : ∀ n : ℕ, (n : k) = 0 → (p : ℤ) ∣ n := fun n hn =>
    Int.natCast_dvd_natCast.mpr ((Cyclo.cast_zero_iff D.prime D.char n).mp hn)
  rcases Int.eq_nat_or_neg i with ⟨n,rfl | rfl⟩
  · exact zero n (by simpa using hz)
  · exact dvd_neg.mpr (zero n (by simpa using hz))

include D in
def O : LocalOrder (p : R) ℤ where
  σ := p
  f := Int.castRingHom R
  uniform := map_natCast _ _
  residue := D.reflect
  digits := D.digits
  regular := D.uniform.regular

abbrev T := D.O.Tate E

def action : Γ →* Module.End R D.T := D.O.action H (fun g i x => map_zsmul (H g) i x)

theorem surj : Function.Surjective (D.O.isogeny E) := by
  intro x
  obtain ⟨y,rfl⟩ := D.divisible x
  exact ⟨y,Nat.cast_smul_eq_nsmul ℤ p y⟩

def tower : Tower (p : R) D.action N H :=
  D.O.tower H (fun g i x => map_zsmul (H g) i x) D.surj D.orbit

theorem compatible : D.tower.Compatible :=
  D.O.compatible H (fun g i x => map_zsmul (H g) i x) D.surj D.orbit

theorem phi (x : E) : D.tower.φ x = p • x := Nat.cast_smul_eq_nsmul ℤ p x

def identify : (p : AddMonoid.End E).ker ≃+ D.tower.φ.ker where
  toFun x := ⟨x.val, by
    rw [AddMonoidHom.mem_ker,D.phi,← AddMonoid.End.natCast_apply]
    exact x.property⟩
  invFun x := ⟨x.val, by
    rw [AddMonoidHom.mem_ker,AddMonoid.End.natCast_apply,← D.phi]
    exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def basis : (Two → R) ≃ₗ[R] D.T :=
  (D.tower.lift_basis D.digits ρ D.onto D.ker (D.first.trans D.identify)
    D.compatible D.uniform D.complete).choose

theorem first_all (x : Two → R) : D.tower.t 1 (D.basis x) = (D.first (ρ ∘ x)).val :=
  (D.tower.lift_basis D.digits ρ D.onto D.ker (D.first.trans D.identify)
    D.compatible D.uniform D.complete).choose_spec x

theorem first_basis (i : Two) :
    D.tower.t 1 (D.basis (Pi.single i 1)) = (D.first (Pi.single i 1)).val := by
  have h : ρ ∘ (Pi.single i 1 : Two → R) = Pi.single i 1 := by
    funext j
    by_cases e : j = i <;> simp [e,Pi.single_apply]
  rw [D.first_all,h]

end TateData
end Selmer.SwitchRing.Frame.Arithmetic

#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.digits
#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.tower
#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.compatible
#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.phi
#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.first_basis
