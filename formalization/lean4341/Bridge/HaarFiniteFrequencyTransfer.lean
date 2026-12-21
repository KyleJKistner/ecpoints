import Bridge.PowerLocalExtreme
import Bridge.HaarFiniteSampleCuts

/-!
# Passing from central frequencies to the whole conductor

A count on any band with one open lower endpoint differs from the
corresponding full count by at most the number of extreme factors and
one endpoint. All probabilities refer to the original, labeled law.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite.Tame
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open Filter Topology Asymptotics
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G]
  {S : PrimeSet} {I : ℝ → PrimeSet} {A : ℝ → Nat.Primes → Finset G}

theorem prob_cover {Ω : Type*} [Fintype Ω] {P Q R : Ω → Prop}
    (h : ∀ x, P x → Q x ∨ R x) : prob P ≤ prob Q + prob R := by
  rw [prob_eq_expect,prob_eq_expect,prob_eq_expect,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ => ?_
  by_cases hp : P x
  · rcases h x hp with hq | hr
    · simp only [hp,hq,↓reduceIte]
      split <;> norm_num
    · simp only [hp,hr,↓reduceIte]
      split <;> norm_num
  · simp only [hp,↓reduceIte]
    split <;> split <;> norm_num

def frequencyLimit (f : ∀ X, Sample G S X → ℝ) (γ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun X => prob (fun x : Sample G S X =>
    δ ≤ |f X x / scale X - γ|)) atTop (𝓝 0)

theorem frequencyLimit.congr {f g : ∀ X, Sample G S X → ℝ} {γ : ℝ}
    (hf : frequencyLimit f γ) {D : ℝ → ℕ → ℝ}
    (hD : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun X => eventProb G S X (fun m => δ * scale X ≤ D X m)) atTop (𝓝 0))
    (hfg : ∀ᶠ X in atTop, ∀ x : Sample G S X,
      |f X x - g X x| ≤ D X x.1.val + 1) : frequencyLimit g γ := by
  intro δ hd
  have h₁ := hf (δ/2) (by positivity)
  have h₂ := sample_cut G S (fun X m => δ / 4 * scale X ≤ D X m)
    (hD (δ/4) (by positivity))
  have hsum := h₁.add h₂
  rw [zero_add] at hsum
  refine squeeze_zero' (Eventually.of_forall fun _ => prob_nonneg _) ?_ hsum
  filter_upwards [hfg, scale_top.eventually_gt_atTop 0,
    scale_top.eventually_ge_atTop (1 / (δ/4))] with X h ht hlarge
  apply prob_cover
  intro x hx
  by_cases h₀ : δ/2 ≤ |f X x / scale X - γ|
  · exact Or.inl h₀
  refine Or.inr (le_of_not_gt fun hb => ?_)
  have h₃ := (div_le_iff₀ (show 0 < δ/4 by positivity)).mp hlarge
  have h₄ : |g X x / scale X - f X x / scale X| < δ / 2 := by
    rw [← sub_div,abs_div,abs_of_pos ht,div_lt_iff₀ ht,abs_sub_comm]
    linarith only [h x,hb,h₃]
  exact hx.not_gt ((abs_sub_le _ (f X x / scale X) _).trans_lt
    (by linarith only [h₄,not_le.mp h₀]))

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.prob_cover
#print axioms ECPoints.Conductor.HaarFinite.Tame.frequencyLimit.congr
