import Bridge.ProcyclicMarginsUniform
import Bridge.ProcyclicMarginsDichotomy
import Bridge.PowerReplacementMargin

/-!
# From nominal widths to the replacement product multiplier

All three inputs use pre-label data. Lost credit, outside price and
fixed height may each be charged the entire error allowance.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Margin
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal.Replacement
variable {X : Type} {l : Filter X} {T A B L F : X → ℝ} {a r : ℝ}
    {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
    {d : ℕ} {m : X → ℕ} (P : ∀ x, ArrayData E p d (m x))
    (I : X → Finset Nat.Primes)

def outside (x : X) : ℝ := ((∑ v ∈ I x, (P x).base.chance v : ℚ) : ℝ)

def attended (x : X) : ℝ := ((∑ i, (P x).rho i : ℚ) : ℝ)

theorem Wide.array_load (w : Wide l T A B L a) (hT : Tendsto T l atTop)
    (loss : Slope l T F r) (tiny : r ≤ a/24)
    (fixed : ∀ᶠ x in l, ((P x).base.fixedRank (I x) : ℝ) ≤ F x)
    (other : ∀ᶠ x in l, outside P I x ≤ B x - L x + A x + F x)
    (keep : ∀ᶠ x in l, L x - F x ≤ attended P x)
    (nn : ∀ᶠ x in l, 0 ≤ A x) :
    ∀ᶠ x in l, ((P x).base.load (I x) : ℝ) + a/4*T x < ((P x).credit : ℝ) := by
  have h := wide_reserve (H := fun x => ((P x).base.fixedRank (I x) : ℝ))
    (R := outside P I) (N := attended P) hT w.pos w.all w.selected
    (w.rare.add loss) (by simpa only [zero_add] using tiny)
    (by filter_upwards [fixed,nn] with x hx ha; exact hx.trans (le_add_of_nonneg_left ha))
    (by filter_upwards [other] with x hx; rwa [← add_assoc])
    (by filter_upwards [keep,nn] with x hx ha; exact
      (sub_le_sub_left (le_add_of_nonneg_left ha) _).trans hx)
  filter_upwards [h] with x hx
  have he : ((P x).base.load (I x) : ℝ) ≤
      ((P x).base.fixedRank (I x) : ℝ) + 3 * outside P I x := by
    unfold outside
    exact_mod_cast (P x).base.load_le (I x)
  have hc : ((P x).credit : ℝ) = 2 * attended P x / 3 := by
    rw [ArrayData.credit,attended,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_ofNat]
  rw [hc]
  exact lt_of_le_of_lt (add_le_add_left he _) hx

theorem Wide.array_multiplier (w : Wide l T A B L a) (hT : Tendsto T l atTop)
    (loss : Slope l T F r) (tiny : r ≤ a/24)
    (fixed : ∀ᶠ x in l, ((P x).base.fixedRank (I x) : ℝ) ≤ F x)
    (other : ∀ᶠ x in l, outside P I x ≤ B x - L x + A x + F x)
    (keep : ∀ᶠ x in l, L x - F x ≤ attended P x)
    (nn : ∀ᶠ x in l, 0 ≤ A x) :
    ∀ᶠ x in l, ((P x).multiplier (I x) : ℝ) < Real.exp (-(a/4*T x)) ∧
      (P x).multiplier (I x) ≤ 1 := by
  filter_upwards [w.array_load P I hT loss tiny fixed other keep nn,
    hT.eventually_gt_atTop 0] with x hx ht
  have h := mul_pos (div_pos w.pos (by norm_num : (0 : ℝ) < 4)) ht
  constructor
  · apply lt_of_le_of_lt ((P x).multiplier_le (I x))
    rw [Real.exp_lt_exp,Rat.cast_sub]
    linarith only [hx]
  · apply (P x).sufficient (I x)
    have he : ((P x).base.load (I x) : ℝ) ≤ ((P x).credit : ℝ) := by
      linarith only [hx,h]
    exact_mod_cast he

end ECPoints.Curve.Sampling.Moments.Counts.Margin

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.Wide.array_load

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.Wide.array_multiplier
