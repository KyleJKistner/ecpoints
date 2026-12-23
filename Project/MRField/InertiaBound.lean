import MRField.QuotientCyclotomic
import MRField.InertiaNorm

/-!
# A uniform local truncation, including after every lattice change

At ramified places every invariant p-primary element is killed by p.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Isogeny.Kernel
open MRField Orbit
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} {p a l : ℕ} [hp : Fact p.Prime]
    {φ : G →* Indices p a} {hc : IsLocallyConstant φ}
    (N : Isogeny.Kernel (twist (LastStep p a) ρ φ hc) (delta p a M) l)
variable {I U : Subgroup G} (good : InertiaGood ρ I p)
  (hr : ¬ I ≤ φ.ker)

local notation "W" => twist (LastStep p a) ρ φ hc
local notation "R" => shift (LastStep p a) M

theorem torsion_lift {y : Points p a M} {n : ℕ} (hy : (p^n) • N.q y = 0) :
    (p^(l+n)) • y = 0 := by
  rw [← map_nsmul] at hy
  rw [pow_add p l n,mul_smul]
  exact (ramified p a ρ φ hc).killed
    (show (delta p a M ^ l) ((p^n) • y) = 0 from
      N.killed ((QuotientAddGroup.eq_zero_iff _).mp hy))

include good hr in
theorem invariant_p {x : N.Space} {n : ℕ} (hx : (p^n) • x = 0)
    (hi : ∀ g ∈ I, N.action.act g x = x) : p • x = 0 := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective N.C x
  have hy := N.torsion_lift hx
  obtain ⟨t,ht,ho⟩ := inertia_last hr
  have h (i : ℕ) : N.q (R (((φ t)⁻¹)^i) y) = N.q y := by
    have e : (W).act (t^i) y = R (((φ t)⁻¹)^i) y := by
      apply Subtype.ext
      funext j
      rw [twist_apply,shift_apply,map_pow φ t i,inv_pow]
      exact InertiaGood.torsion good (I.pow_mem ht i) _ (n := l+n)
        (congrFun (congrArg Subtype.val hy) _)
    rw [← e,← N.act]
    exact hi _ (I.pow_mem ht _)
  have e := congrArg N.q (sum_rot (show orderOf (φ t)⁻¹ = p by rw [orderOf_inv,ho]) y)
  rw [map_sum,map_zero] at e
  simpa only [h,Finset.sum_const,Finset.card_range] using e

include good hr in
theorem invariant_level {x : N.Space} {n : ℕ} (hx : (p^n) • x = 0)
    (hi : ∀ g ∈ I, N.action.act g x = x) : x ∈ level N.parameter (Coeff.e p a) := by
  have h : (p^1) • x = 0 := by rw [pow_one]; exact N.invariant_p good hr hx hi
  simpa only [mul_one] using N.killed_by_power h

end MRField.Isogeny.Kernel
#print axioms MRField.Isogeny.Kernel.invariant_level
