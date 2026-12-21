import Bridge.PowerLocalApproxCounts
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Concentration at a diverging scale

The index set, sample space and target weights can vary with the bound.
The same relative precision is required uniformly over the single and
distinct pair estimates at each sufficiently large bound.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ECPoints.PowerLocal.ApproxCounts
open Filter Topology Asymptotics Conditioning

private theorem error_lt {M T K ε C : ℝ} (hM : 0 ≤ M) (hT : 0 < T) (hC : 0 < C)
    (he : 0 < ε) (hb : M ≤ K * T) (hs : 3 * ε * K ^ 2 ≤ C / 2)
    (hl : 2 * (1 + ε) * K / C < T) :
    (1 + ε) * M + 3 * ε * M ^ 2 < C * T ^ 2 := by
  have hh : (1 + ε) * K < C / 2 * T := by
    linarith only [(div_lt_iff₀ hC).mp hl]
  calc
    _ ≤ (1 + ε) * (K * T) + 3 * ε * (K * T) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM hb 2) (by positivity))
    _ = (1 + ε) * K * T + (3 * ε * K ^ 2) * T ^ 2 := by ring
    _ < C / 2 * T * T + C / 2 * T ^ 2 :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hh hT)
        (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
    _ = _ := by ring

variable {D : Type*} {l : Filter D} {Ω ι : D → Type*} [∀ x, Finite (Ω x)]
  (I : ∀ x, Finset (ι x)) (H : ∀ x, ι x → Ω x → Prop) (w : ∀ x, ι x → ℝ)
  (T : D → ℝ)

/-- Concentration about the target sum on the scale T. -/
theorem tendsto_tail (hT : Tendsto T l atTop)
    (hw : ∀ᶠ x in l, ∀ i ∈ I x, 0 ≤ w x i)
    (hM : (fun x => mass (I x) (w x)) =O[l] T)
    (h₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, Singles (I x) (H x) (w x) ε)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, Pairs (I x) (H x) (w x) ε)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x => prob (fun a : Ω x =>
      δ * T x ≤ |count (I x) (H x) a - mass (I x) (w x)|)) l (𝓝 0) := by
  obtain ⟨K, _, hk⟩ := isBigO_iff'.mp hM
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let C := δ ^ 2 * η
  have hC : 0 < C := by unfold C; positivity
  let ε := C / (6 * (K ^ 2 + 1))
  have he : 0 < ε := by unfold ε; positivity
  have hs : 3 * ε * K ^ 2 ≤ C / 2 := by
    have hz : ε * (6 * (K ^ 2 + 1)) = C := div_mul_cancel₀ _ (by positivity)
    linarith only [hz, he]
  filter_upwards [hw, hk, h₁ ε he, h₂ ε he, hT.eventually_gt_atTop 0,
    hT.eventually_gt_atTop (2 * (1 + ε) * K / C)] with x hx hb h1 h2 hpos hl
  have hm := mass_nonneg (I x) (w x) hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hm, abs_of_pos hpos] at hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (prob_nonneg _)]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (δ * T x))
  refine (tail_le (I x) (H x) (w x) he.le hx h1 h2 (mul_pos hδ hpos).le).trans_lt ?_
  exact (error_lt hm hpos hC he hb hs hl).trans_eq (by unfold C; ring)

private theorem event_le {A : Type*} [Finite A] {P Q : A → Prop}
    (h : ∀ a, P a → Q a) : prob P ≤ prob Q := by
  have hc : Nat.card (Subtype P) ≤ Nat.card (Subtype Q) :=
    Nat.card_le_card_of_injective (fun a => (⟨a.val, h a.val a.property⟩ : Subtype Q))
      (fun _ _ he => Subtype.ext (congrArg (fun a : Subtype Q => a.val) he))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)

/-- A limiting target frequency gives the corresponding convergence in
probability of the observed frequency, without a separate growth bound. -/
theorem tendsto_ratio {γ : ℝ} (hT : Tendsto T l atTop)
    (hw : ∀ᶠ x in l, ∀ i ∈ I x, 0 ≤ w x i)
    (hM : Tendsto (fun x => mass (I x) (w x) / T x) l (𝓝 γ))
    (h₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, Singles (I x) (H x) (w x) ε)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, Pairs (I x) (H x) (w x) ε)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x => prob (fun a : Ω x =>
      δ ≤ |count (I x) (H x) a / T x - γ|)) l (𝓝 0) := by
  have hB : (fun x => mass (I x) (w x)) =O[l] T := by
    refine IsBigO.of_bound (γ + 1) ?_
    filter_upwards [hw, hT.eventually_gt_atTop 0, hM.eventually_lt_const (lt_add_one γ)]
      with x hx ht hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mass_nonneg _ _ hx), abs_of_pos ht]
    exact ((div_lt_iff₀ ht).mp hb).le
  have hhalf := half_pos hδ
  refine squeeze_zero' (Eventually.of_forall fun _ => prob_nonneg _) ?_
    (tendsto_tail I H w T hT hw hB h₁ h₂ hhalf)
  filter_upwards [hT.eventually_gt_atTop 0, Metric.tendsto_nhds.mp hM _ hhalf]
    with x ht hm
  rw [Real.dist_eq] at hm
  apply event_le
  intro a ha
  have he := ha.trans (abs_sub_le _ (mass (I x) (w x) / T x) _)
  rw [← sub_div, abs_div, abs_of_pos ht] at he
  apply (le_div_iff₀ ht).mp
  linarith only [he, hm]

end ECPoints.PowerLocal.ApproxCounts
