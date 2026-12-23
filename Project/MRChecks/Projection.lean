import Mathlib.GroupTheory.Exponent
import Mathlib.Data.ZMod.Basic

/-!
# Choosing a split inertia label for a fixed abelian group

A lift of one under the projection can be chosen to have the full
exponent. This lets a single split type both retain the original
sampling law and randomize all the projected unramified readings.
-/
set_option autoImplicit false
namespace MRChecks.Projection

variable {G : Type} [AddCommGroup G]

theorem lift_one {n : ℕ} [NeZero n] (f : G →+ ZMod n) (onto : Function.Surjective f)
    (k : ℕ) (x : G) (hx : k • x ≠ 0) :
    ∃ g, f g = 1 ∧ k • g ≠ 0 := by
  obtain ⟨y,hy⟩ := onto 1
  by_cases h : k • y = 0
  · let t := (1 - f x).val
    refine ⟨x + t • y,?_,?_⟩
    · rw [map_add,map_nsmul,hy,Nat.smul_one_eq_cast,ZMod.natCast_zmod_val,add_sub_cancel]
    · rwa [smul_add,smul_comm k t,h,smul_zero,add_zero]
  exact ⟨y,hy,h⟩

theorem full {p m n : ℕ} [NeZero n] (prime : p.Prime)
    (exp : AddMonoid.exponent G = p^(m+1)) (f : G →+ ZMod n)
    (onto : Function.Surjective f) : ∃ g, f g = 1 ∧ addOrderOf g = p^(m+1) := by
  have mx : ∀ x : G, p^(m+1) • x = 0 :=
    AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp (dvd_of_eq exp)
  have ex : ∃ x : G, p^m • x ≠ 0 := by
    by_contra! all
    have e := AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr all
    rw [exp] at e
    exact (Nat.not_dvd_of_pos_of_lt (Nat.pow_pos prime.pos)
      (Nat.pow_lt_pow_right prime.one_lt (Nat.lt_succ_self m))) e
  obtain ⟨x,hx⟩ := ex
  obtain ⟨g,hg,u⟩ := lift_one f onto _ x hx
  obtain ⟨j,hj,eq⟩ := (Nat.dvd_prime_pow prime).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (mx g))
  by_cases lower : j ≤ m
  · have d : addOrderOf g ∣ p^m := by rw [eq]; exact Nat.pow_dvd_pow _ lower
    exact False.elim (u (addOrderOf_dvd_iff_nsmul_eq_zero.mp d))
  exact ⟨g,hg,eq.trans (congrArg (p^·) (by omega))⟩

end MRChecks.Projection
#print axioms MRChecks.Projection.full
