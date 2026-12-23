import MRField.InertiaDivision
import MRField.InertiaLast

/-!
# Replacing a local primitive by a torsion primitive

Divide the primitive by p. Sum its untwisted translates along a last
order-p rotation in inertia. The resulting point has the original
twisted coboundary and is killed by a power of p.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
namespace MRField.Orbit
open MRField
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} {p a l n : ℕ} [hp : Fact p.Prime]
    {φ : G →* Indices p a} {hc : IsLocallyConstant φ}
    {I : Subgroup G}
local notation "W" => twist (LastStep p a) ρ φ hc
local notation "R" => shift (LastStep p a) M
variable (good : InertiaGood ρ I p)
    {w : Points p a M}
    {t : G}
include good
variable [I.Normal]

theorem inertia_sum (hw : ∀ g, (p^n) • ((W).boundary w g) = 0)
    (ht : t ∈ I) (ho : orderOf (φ t) = p) :
    ∃ y : Points p a M, (p^n) • y = 0 ∧ (W).boundary y = (W).boundary (p • w) := by
  let F (i : ℕ) := R (φ (t^i)) ((W).act (t^i) w)
  refine ⟨∑ i ∈ Finset.range p, F i,?_,?_⟩
  · have fix (g : G) : (W).act g ((p^n) • w) = (p^n) • w := by
      rw [map_nsmul,← sub_eq_zero,← smul_sub]
      exact hw g
    have h (i : ℕ) : (p^n) • F i = R (φ t ^ i) ((p^n) • w) := by
      unfold F
      rw [← map_nsmul,← map_nsmul,fix,map_pow]
    rw [Finset.smul_sum]
    simp only [h]
    exact sum_rot ho _
  funext g
  have h (i : ℕ) : (W).act g (F i) - F i = (W).boundary w g :=
    inertia_translate good hw (I.pow_mem ht _) g
  rw [DiscreteAction.boundary,map_sum,← Finset.sum_sub_distrib]
  simp only [h,Finset.sum_const,Finset.card_range,DiscreteAction.boundary_nsmul]

theorem inertia_primitive (div : Function.Surjective (fun x : M => p • x))
    (hr : ¬ I ≤ φ.ker) (w : Points p a M)
    (hw : ∀ g, (p^n) • ((W).boundary w g) = 0) :
    ∃ y : Points p a M, (p^(n+1)) • y = 0 ∧ (W).boundary y = (W).boundary w := by
  obtain ⟨t,ht,ho⟩ := inertia_last hr
  obtain ⟨v,rfl⟩ := divide (LastStep p a) p div w
  apply inertia_sum good _ ht ho
  intro g
  rw [pow_succ p n,mul_smul,← DiscreteAction.boundary_nsmul]
  exact hw g

end MRField.Orbit
#print axioms MRField.Orbit.inertia_primitive
