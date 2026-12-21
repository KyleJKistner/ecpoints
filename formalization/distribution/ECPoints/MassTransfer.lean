import ECPoints.AllDegrees
import ECPoints.EvenMass
import ECPoints.Discriminant

/-!
# From local data to the parity obstruction

The dyadic branch includes both checks on the valuations and the sign table.
The degree-five branch at 3 uses the discrete masses of tame fields of
(e,f) equal to (5,1), (4,1) and (2,2). For other degrees the local
hypotheses here are sufficient. The hypotheses make no assertion that
every elliptic curve meets them.
-/
namespace ECPoints.MassTransfer
open Finset Nat.Partition LocalProduct Dyadic EvenMass AllDegrees
noncomputable section

/-- The two terms of degree two at 3 have opposite signs. The three
variables below describe the remaining fields after cancellation. -/
theorem quintic_three (s : Bool) (a b : ℤ) :
    (if s then (1:ℝ) else -1) / 81 + (a:ℝ) / 54 + (b:ℝ) / 36 ≠ 0 := by
  intro h
  have h' : (if s then 4 else -4 : ℤ) + 6*a + 9*b = 0 := by
    cases s
    · have e : (-4:ℝ) + 6*a + 9*b = 0 := by norm_num at h; linarith
      exact_mod_cast e
    · have e : (4:ℝ) + 6*a + 9*b = 0 := by norm_num at h; linarith
      exact_mod_cast e
  split at h' <;> omega

/-- Inputs are the signed local masses, after dividing by the base sign
and the unsigned mass. The denominator can include a global sign. -/
inductive Hyp (n : ℕ) : ℝ → Prop
  | even (t : ℝ) (ht : 0 < t) (hq : t ≤ 1/2) (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
      (d : ℝ) (hd : d ≠ 0) : Hyp n (convolution (initial t (n-1)) (expCoeff b) n / d)
  | toric (q : ℕ) (hq : 2 ≤ q) (s : Finset n.Partition) (w : n.Partition → ℤ)
      (hs : indiscrete n ∈ s) (hw : IsUnit (w (indiscrete n)))
      (d : ℝ) (hd : d ≠ 0) : Hyp n ((localNumerator s q w : ℝ)/d)
  | five (h : n = 5) (s : Bool) (a b : ℤ) (d : ℝ) (hd : d ≠ 0) :
      Hyp n (((if s then (1:ℝ) else -1) / 81 + (a:ℝ) / 54 + (b:ℝ) / 36) / d)
  | three (h : n = 3) (p : ℕ) (hp : 2 ≤ p) (μ : ℝ) (hl : LocalLaw p μ) : Hyp n μ

theorem Hyp.nonzero {n : ℕ} {μ : ℝ} (hn : 3 ≤ n) (h : Hyp n μ) : μ ≠ 0 := by
  cases h with
  | even t ht hq b hb d hd =>
    exact div_ne_zero (ne_of_gt ((pow_pos ht _).trans_le (signed_mass_lower ht hq hb n))) hd
  | toric q hq s w hs hw d hd =>
    exact div_ne_zero (by exact_mod_cast local_ne_zero (by omega) hq s w hs hw) hd
  | five _ s a b d hd => exact div_ne_zero (quintic_three s a b) hd
  | three _ p hp μ hl =>
    have v := local_bounds hp hl
    intro e
    rw [e, abs_zero] at v
    obtain ⟨_,_,v₃⟩ := v
    have a : 0 < (c p : ℝ) := lt_of_lt_of_le zero_lt_one (c_ge p)
    have b : 0 < D p := by linarith [D_ge p hp]
    have u : 0 < 1 / ((c p : ℝ) * D p) := by positivity
    linarith

/-- r counts real places when the dimension is odd. Other archimedean
signs and normalization factors are absorbed into a. -/
theorem all_degrees {ι : Type*} {n : ℕ} (hn : 3 ≤ n) (s : Finset ι)
    (μ : ι → ℝ) (law : ∀ v ∈ s, Hyp n (μ v)) (r : ℕ) (a P : ℝ) (ha : a ≠ 0)
    (mean : 1-2*P = a * (arch n : ℝ)^r * ∏ v ∈ s, μ v) : P ≠ 1/2 := by
  have hp := prod_ne_zero_iff.mpr (fun v hv => Hyp.nonzero hn (law v hv))
  have harch : (arch n : ℝ) ≠ 0 := by exact_mod_cast arch_ne_zero hn
  intro e
  rw [e] at mean
  exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero r harch)) hp (by linarith)


/-- Local inputs to the all-curve cubic obstruction. The good/even case
uses two bounds on conditional means. In the two odd additive cases the
unramified contribution has already been cancelled. -/
inductive CubicInput : ℕ → ℝ → Prop
  | even (p : ℕ) (u v : ℝ) (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1) :
      CubicInput p (((p : ℝ)^2 + (p * u + v)) / D p)
  | split (p : ℕ) : CubicInput p ((1 - (p:ℝ)) / D p)
  | nonsplit (p : ℕ) : CubicInput p ((1 + (p:ℝ)) / D p)
  | atThree (neg : ℕ → Bool) (u : ℝ) :
      CubicInput 3 ((3 * (u + -u) / 2 + (signed (range 9) w3 neg : ℝ) / 27) / 13)
  | atTwo (d b a x y z : ℕ) (X Y Z : ℤ)
      (norm : d < 12 ∨ b < 6 ∨ a < 4) (good : d ≤ 3*a)
      (hx : 3*a ≤ 6+d → X ≡ (x:ℤ) [ZMOD 64])
      (hy' : 2*b ≤ 6+d → Y ≡ (y:ℤ) [ZMOD 64]) (hz : Z ≡ (z:ℤ) [ZMOD 4])
      (disc : 2^(3*a)*X^3 - 2^(2*b)*Y^2 = 27*2^(6+d)*Z)
      (bx : x < 64) (by' : y < 64) (bz : z < 4)
      (ox : x % 2 = 1) (oy : y % 2 = 1) (oz : z % 2 = 1)
      (hsw : W (rowAt d b a) x y z 1 ≠ W (rowAt d b a) x y z 5) (neg : Bool) :
      CubicInput 2 (dyadicMass (rowAt d b a) (twice (rowAt d b a)) x y z neg)

theorem to_local_law {p : ℕ} {μ : ℝ} (h : CubicInput p μ) : LocalLaw p μ := by
  cases h with
  | even p u v hu hv =>
    have h₀ : (0 : ℝ) ≤ p := by positivity
    apply LocalLaw.even
    · nlinarith [mul_le_mul_of_nonneg_left hu.1 h₀]
    · nlinarith [mul_le_mul_of_nonneg_left hu.2 h₀]
  | split _ => exact LocalLaw.split
  | nonsplit _ => exact LocalLaw.nonsplit
  | atThree neg u =>
    rw [add_neg_cancel,mul_zero,zero_div,zero_add,div_div]
    exact wild_three neg
  | atTwo d b a x y z X Y Z norm good hx hy' hz disc bx by' bz ox oy oz hsw neg =>
    exact (law_of_discriminant norm good hx hy' hz disc bx by' bz ox oy oz hsw neg).2.2

theorem cubic {s : Finset ℕ} {μ : ℕ → ℝ} {P : ℝ}
    (law : ∀ p ∈ s, 2 ≤ p ∧ CubicInput p (μ p))
    (mean : P = 1 / 2 + (∏ p ∈ s, μ p) / 4) :
    6 / 13 ≤ P ∧ P ≤ 3 / 4 ∧ P ≠ 1 / 2 ∧ 1 / (4 * gapDen s) ≤ |P - 1 / 2| :=
  parity_bias s μ P (fun p hp => ⟨(law p hp).1,to_local_law (law p hp).2⟩) mean

end
end ECPoints.MassTransfer
#print axioms ECPoints.MassTransfer.cubic
#print axioms ECPoints.MassTransfer.all_degrees
