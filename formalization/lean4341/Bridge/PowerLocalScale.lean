import Bridge.HaarFiniteInertiaRead
import Bridge.HaarFiniteCentralCount

/-!
# Returning to the original logarithmic scale

The adjusted tame cutoff divides X by two positive costs drawn from fixed
finite types. Thus log log of the adjusted cutoff is uniformly asymptotic
to log log X. This permits any real statistic on the marked sample.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6400
namespace ECPoints.PowerLocal.Scale
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame ECPoints.Statement
open Filter Topology Conditioning
open scoped Classical

/-- Fixed positive rescaling of X changes the scale by a vanishing amount. -/
theorem difference {c : ℝ} (hc : 0 < c) :
    Tendsto (fun X => scale (X / c) - scale X) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun X => Real.log c / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hratio : Tendsto (fun X => Real.log (X / c) / Real.log X) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hsmall
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop 0]
      with X hX hx
    rw [Real.log_div hX.ne' hc.ne', sub_div, div_self hx.ne']
  have hl := hratio.log one_ne_zero
  rw [Real.log_one] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop c, Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with X hX hx
  exact Real.log_div (Real.log_pos ((one_lt_div hc).mpr hX)).ne' hx.ne'

theorem ratio {c : ℝ} (hc : 0 < c) :
    Tendsto (fun X => scale (X / c) / scale X) atTop (𝓝 1) := by
  have ht := ((difference hc).div_atTop scale_top).add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [scale_top.eventually_gt_atTop 0] with X hX
  rw [sub_div, div_self hX.ne', sub_add_cancel]

variable {G : Type} [CommGroup G] [Fintype G] (p : Nat.Primes) (T : PrimeSet)

/-- The ratio estimate is simultaneous over all wild and finite tame choices. -/
theorem coordinates (G : Type) [CommGroup G] [Fintype G] (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ x : Coordinates p n G X,
      |scale (adjusted T x) / scale X - 1| < ε := by
  have hall : ∀ᶠ X : ℝ in atTop, ∀ w : Choices p n G, ∀ b : Split.BadChoices G {p} T,
      |scale (X / ((cost w : ℝ) * Split.cost b)) / scale X - 1| < ε := by
    apply eventually_all.mpr
    intro w
    apply eventually_all.mpr
    intro b
    simpa only [Real.dist_eq] using
      Metric.tendsto_nhds.mp (ratio (mul_pos (cost_real_pos w) (Split.cost_pos b))) ε hε
  filter_upwards [hall] with X h x
  rw [adjusted, div_div]
  exact h x.1 (Split.record T x.2)

variable (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

theorem uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ φ : ↥(MarkedSpace G X),
      |scale (adjusted T (markedCoordinates p hp hG φ)) / scale X - 1| < ε :=
  (coordinates p T G (level p hG) hε).mono fun _ h φ => h (markedCoordinates p hp hG φ)

private theorem compare {u v a γ δ : ℝ}
    (hr : |v / u - 1| < min (1 / 2 : ℝ) (δ / (2 * (|γ| + 1))))
    (ha : δ ≤ |a / u - γ|) : δ / 4 ≤ |a / v - γ| := by
  have hhalf := hr.trans_le (min_le_left _ _)
  have hpos : 0 < v / u := by linarith only [(abs_lt.mp hhalf).1]
  have hb : |v / u| ≤ 2 := by
    rw [abs_of_pos hpos]
    linarith only [(abs_lt.mp hhalf).2]
  have hv : v ≠ 0 := (div_ne_zero_iff.mp hpos.ne').1
  have hg : |v / u - 1| * |γ| < δ / 2 := by
    have h₁ := (lt_div_iff₀ (show 0 < 2 * (|γ| + 1) by positivity)).mp
      (hr.trans_le (min_le_right _ _))
    linarith only [h₁, abs_nonneg (v / u - 1)]
  have he : a / u - γ = v / u * (a / v - γ) + (v / u - 1) * γ := by
    rw [mul_sub, div_mul_eq_mul_div, mul_div_cancel₀ _ hv]
    ring
  rw [he] at ha
  have h := ha.trans (abs_add_le _ _)
  rw [abs_mul, abs_mul] at h
  linarith only [h, hg, mul_le_mul_of_nonneg_right hb (abs_nonneg (a / v - γ))]

private theorem mono {A : Type*} [Finite A] {P Q : A → Prop}
    (h : ∀ a, P a → Q a) : prob P ≤ prob Q := by
  have hc : Nat.card (Subtype P) ≤ Nat.card (Subtype Q) :=
    Nat.card_le_card_of_injective (fun a => (⟨a.val, h a.val a.property⟩ : Subtype Q))
      (fun _ _ he => Subtype.ext (congrArg (fun a : Subtype Q => a.val) he))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)

/-- A limit in probability with the adjusted normalization has the same
limit at the original scale. No boundedness of f is required. -/
theorem replace (f : ∀ X, ↥(MarkedSpace G X) → ℝ) {γ : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → Tendsto (fun X => prob (fun φ : ↥(MarkedSpace G X) =>
      δ ≤ |f X φ / scale (adjusted T (markedCoordinates p hp hG φ)) - γ|)) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun X => prob (fun φ : ↥(MarkedSpace G X) =>
      δ ≤ |f X φ / scale X - γ|)) atTop (𝓝 0) := by
  intro δ hd
  refine squeeze_zero' (Eventually.of_forall fun _ => prob_nonneg _) ?_ (h (δ / 4) (by positivity))
  have hε : 0 < min (1 / 2 : ℝ) (δ / (2 * (|γ| + 1))) := by positivity
  filter_upwards [uniform p T hp hG hε] with X hx
  have : Finite (Characters G X) := finite_characters p hp hG X
  have : Finite ↥(MarkedSpace G X) := Finite.of_injective _ (markedEquiv p hp hG X).injective
  exact mono fun φ hφ => compare (hx φ) hφ

end ECPoints.PowerLocal.Scale
