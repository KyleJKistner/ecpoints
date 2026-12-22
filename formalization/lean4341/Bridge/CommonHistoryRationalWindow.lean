import Bridge.CommonHistoryRationalTest

/-!
# Complex Chebotarev tests on rational conjugacy intervals
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.FrobeniusAverage
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North

open ECPoints.Exclusion.PrimeIdeals

variable (K : IntermediateField ℚ QB) [NumberField K] [IsGalois ℚ K]
    (f : Gal(K/ℚ) → ℂ)
    (hf : ∀ x g, f (g⁻¹*x*g) = f x)
    (hg : ∀ x y, Subgroup.zpowers x = Subgroup.zpowers y → f x = f y)
    {B : ℝ} (hB : 0 ≤ B) (bound : ∀ x, ‖f x‖ ≤ B)

include hf hg hB bound in
theorem rational_prefix {t e : ℝ}
    (he : ∀ R : Gal(K/ℚ) → Prop, Stable R → Generators R → PrimeError K R t e) :
    ‖∑ q ∈ (rationalBelow t).filter (Unram K), f (atPrime K q) -
      primeMass t * mean f‖ ≤ 2 * B * e := by
  apply rational_functional _ _ _ f _ hf hg hB bound
  intro R hr gen
  rw [Finset.filter_filter]
  exact he R hr gen

include hf hg hB bound in
theorem rational_window (avoid : Finset Nat.Primes)
    (hun : ∀ q ∉ avoid, Unram K q)
    {a b e₁ e₂ : ℝ} (hab : a ≤ b)
    (h₁ : ∀ R : Gal(K/ℚ) → Prop, Stable R → Generators R → PrimeError K R a e₁)
    (h₂ : ∀ R : Gal(K/ℚ) → Prop, Stable R → Generators R → PrimeError K R b e₂) :
    ‖∑ q ∈ window a b avoid, f (atPrime K q) -
      ((primeMass b - primeMass a:ℝ):ℂ) * mean f‖ ≤ B * (2*(e₁+e₂)+avoid.card) := by
  let s := (rationalBelow a).filter (Unram K)
  let t := (rationalBelow b).filter (Unram K)
  let v := window a b avoid
  let g (q : Nat.Primes) := f (atPrime K q)
  have hs : s ⊆ t := Finset.filter_subset_filter _ (rationalBelow_mono hab)
  have hv : v ⊆ t \ s := by
    intro q hq
    obtain ⟨hq,hA⟩ := mem_sdiff.mp hq
    obtain ⟨hq,hq'⟩ := mem_sdiff.mp hq
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hq,hun q hA⟩,fun hz => hq' (mem_filter.mp hz).1⟩
  have hv' : (t \ s) \ v ⊆ avoid := by
    intro q hq
    obtain ⟨hq,hv₀⟩ := mem_sdiff.mp hq
    obtain ⟨hq,hq'⟩ := mem_sdiff.mp hq
    obtain ⟨hq,hu⟩ := mem_filter.mp hq
    by_contra hx
    exact hv₀ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hq,fun hz => hq' (mem_filter.mpr ⟨hz,hu⟩)⟩,hx⟩)
  have hr : ‖∑ q ∈ (t \ s) \ v, g q‖ ≤ (avoid.card:ℝ) * B := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ (t \ s) \ v, B := sum_le_sum (fun q _ => bound _)
      _ = (((t \ s) \ v).card:ℝ) * B := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hv') hB
  have eq : (∑ q ∈ v, g q) - ((primeMass b - primeMass a:ℝ):ℂ) * mean f =
      ((∑ q ∈ t, g q) - primeMass b * mean f) -
      ((∑ q ∈ s, g q) - primeMass a * mean f) -
      (∑ q ∈ (t \ s) \ v, g q) := by
    rw [← sum_sdiff hs,← sum_sdiff hv,Complex.ofReal_sub]
    ring
  rw [eq]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (rational_prefix K f hf hg hB bound h₂)
      (rational_prefix K f hf hg hB bound h₁))) hr).trans ?_)
  exact le_of_eq (by ring)

#print axioms rational_window

end ECPoints.Conductor.HaarFinite.FrobeniusAverage
