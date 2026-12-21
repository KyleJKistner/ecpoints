import Selmer.FrameTateWeil

/-!
# Continuity of the Weil multiplier from finite point orbits

A pair detected at the first level lifts to a pair with a unit value
in the completed coefficient ring. Its projections are units at every
level. The values of the multiplier modulo p^r are therefore determined
by the action on just the two projections of that pair.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic.TateData.WeilLevels
open Primitive

variable {Γ E R k : Type*} [Group Γ] [AddCommGroup E] [CommRing R] [Field k] [Finite k]
  {p : ℕ} {ρ : R →+* k} {H : Γ →* AddMonoid.End E} {N : Γ → Filter Γ}
  {D : TateData p ρ H N} {d : Γ →* R} (P : D.WeilLevels d)

theorem unit_value : ∃ x y, IsUnit (P.integral x y) := by
  obtain ⟨u,v,first⟩ := P.first
  obtain ⟨x,rfl⟩ := D.coord_onto 1 u
  obtain ⟨y,rfl⟩ := D.coord_onto 1 v
  refine ⟨x,y,?_⟩
  rw [← P.integral_reduce] at first
  have nz : P.integral x y ≠ 0 := fun h => first (by rw [h,map_zero])
  obtain ⟨n,w,eq⟩ := D.uniform.factor _ nz
  cases n with
  | zero =>
    rw [eq,pow_zero,one_mul]
    exact w.isUnit
  | succ n =>
    exfalso
    apply first
    apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
    rw [eq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.succ_le_succ (Nat.zero_le n))) _

theorem unit_pair : ∃ x y : D.T, ∀ r, IsUnit (P.pair r (D.coord r x) (D.coord r y)) := by
  obtain ⟨x,y,h⟩ := P.unit_value
  refine ⟨x,y,fun r => ?_⟩
  rw [← P.integral_reduce]
  exact h.map (proj p R r)

include P in
theorem lc_multiplier (r : ℕ) : LC₁ N (fun g => proj p R r (d g)) := by
  obtain ⟨x,y,unit⟩ := P.unit_pair
  intro g
  refine ((D.orbit (D.coord r x).val g).and (D.orbit (D.coord r y).val g)).mono fun h e => ?_
  have ex : D.translate r h (D.coord r x) = D.translate r g (D.coord r x) := Subtype.ext e.1
  have ey : D.translate r h (D.coord r y) = D.translate r g (D.coord r y) := Subtype.ext e.2
  apply (unit r).mul_right_cancel
  rw [← P.equiv,← P.equiv,ex,ey]

end Selmer.SwitchRing.Frame.Arithmetic.TateData.WeilLevels

#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.WeilLevels.unit_value
#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.WeilLevels.unit_pair
#print axioms Selmer.SwitchRing.Frame.Arithmetic.TateData.WeilLevels.lc_multiplier
