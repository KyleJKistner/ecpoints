import Bridge.DiscInertia

/-!
# The extra discriminant factor at the wild prime

When inertia realizes all conjugates and the degree equals the residue
characteristic, the field norm is a rational lift of the residue.
Subtract this lift. The action on the leading term of the remainder
is trivial by injectivity of Frobenius in the residue field.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace ECPoints.Discriminant
open OAI.NumberTheory.RankCircuits.XL North
open NumberField Module
open scoped Classical

namespace Total

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {q : Nat.Primes}
variable (t : Total K q) (deg : finrank ℚ K = q.val)
include deg

/-- The norm of an integral element has the same reduction. -/
theorem norm_lift {x : K} (h : ‖t.v x‖ ≤ 1) :
    ‖t.v (x - (Algebra.norm ℚ x : K))‖ < 1 := by
  rw [map_sub,map_ratCast]
  apply (small_eq_iff q h (by rw [t.abs_norm];exact pow_le_one₀ (norm_nonneg _) h)).mp
  apply (frobenius (kL q) q.val).injective
  change small q (t.v x) ^ q.val = small q (Algebra.norm ℚ x : QL q) ^ q.val
  rw [← small_frob q (Algebra.norm ℚ x : QL q), map_ratCast, t.small_norm h, deg]

/-- A nonzero value has its first term fixed by every inertia lift. -/
theorem drops {x : K} (hx : x ≠ 0) (σ : Gal(K/ℚ)) :
    ‖t.v (σ x - x)‖ < ‖t.v x‖ := by
  obtain ⟨g,hg,he⟩ := t.lift σ
  have hv : t.v x ≠ 0 := (map_ne_zero_iff t.v t.v.injective).mpr hx
  rw [map_sub,he,← hue_one_iff hv]
  apply (frobenius (kL q) q.val).injective
  change (hue q g (t.v x)) ^ q.val = (1 : kL q) ^ q.val
  have heq : ‖t.v x ^ q.val‖ = ‖(Algebra.norm ℚ x : QL q)‖ := by
    rw [norm_pow, t.abs_norm, deg]
  have hne : (Algebra.norm ℚ x : QL q) ≠ 0 :=
    Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx)
  rw [one_pow, ← hue_pow, hue_congr hg heq, hue, map_ratCast, div_self hne, small_one]

theorem two {x : K} (h : ‖t.v x‖ ≤ 1) (σ : Gal(K/ℚ)) :
    ‖t.v (σ x - x)‖ ^ finrank ℚ K ≤ ((q.val : ℝ)⁻¹) ^ 2 := by
  let y : K := x - (Algebra.norm ℚ x : K)
  have he : σ x - x = σ y - y := by
    simp only [y, map_sub, map_ratCast, sub_sub_sub_cancel_right]
  rw [he]
  by_cases hz : y = 0
  · rw [hz, map_zero, sub_zero, map_zero, norm_zero,
      zero_pow (finrank_pos (R := ℚ) (M := K)).ne']
    exact sq_nonneg _
  apply t.discrete (σ y - y) 1
  rw [pow_one]
  exact (pow_lt_pow_left₀ (t.drops deg hz σ) (norm_nonneg _)
    (finrank_pos (R := ℚ) (M := K)).ne').trans_le (t.one (t.norm_lift deg h))

end Total
end ECPoints.Discriminant

#print axioms ECPoints.Discriminant.Total.two
