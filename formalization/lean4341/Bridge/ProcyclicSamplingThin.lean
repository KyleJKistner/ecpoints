import Bridge.ProcyclicSamplingLimit
import Bridge.ProcyclicSamplingPredictions

/-!
# Conditional variance bounded by the mean

This form of the count test does not require control of the number of
candidate primes. Large counts on discarded histories are immaterial.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Trials Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

variable {μ : Law Ω} {q : ℚ} {n : Ω → ℕ}
    {ι : Type*} {I : Finset ι} {H : ι → Ω → Prop} {r : ι → ℚ}

def Thin (μ : Law Ω) (n : Ω → ℕ) (q : ℚ) : Prop :=
  Risk μ (fun g => n g) q q

theorem thin_spread : spread I (fun _ => 1) r ≤ ∑ i ∈ I, r i := by
  unfold spread
  apply sum_le_sum
  intro i _
  nlinarith only [sq_nonneg (r i)]

theorem thin_tests (nonneg : ∀ i ∈ I, 0 ≤ r i) (one : Marginals μ I H r) (two : Pairwise μ I H r) :
    Thin μ (successes I H) (∑ i ∈ I, r i) := by
  let s := spread I (fun _ => 1) r
  have h : Risk μ (fun g => successes I H g) (∑ i ∈ I, r i) (s*total μ) := by
    unfold Risk
    simpa only [score_one,center,one_mul,s] using
      (variance_exact μ I H (fun _ => 1) r one two).le
  have sm : s * total μ ≤ ∑ i ∈ I, r i :=
    (mul_le_mul_of_nonneg_right thin_spread (total_nonneg _)).trans
      (mul_le_of_le_one_right (sum_nonneg nonneg) μ.total)
  exact h.mono sm


def near (T a e : ℝ) (q : ℚ) := |(q : ℝ)/T - a| ≤ e/2

def scaleCost (a e : ℝ) := (|a| + e/2)/(e/2)^2

variable {T a e : ℝ}

theorem scale_nonneg (a : ℝ) (he : 0 < e) : 0 ≤ scaleCost a e :=
  div_nonneg (add_nonneg (abs_nonneg _) (half_pos he).le) (sq_nonneg _)

theorem Thin.cost (thin : Thin μ n q)
    (ht : 0 < T) (he : 0 < e) (fit : near T a e q) :
    (μ.mass (fun g => ¬ |(n g : ℝ)/T - a| ≤ e) : ℝ) ≤ scaleCost a e / T := by
  have hi : (q : ℝ)/T ≤ |a| + e/2 := by
    unfold near at fit
    linarith only [(abs_le.mp fit).2,le_abs_self a]
  have le : (μ.mass (fun g => (e/2*T) ≤ |(n g : ℝ) - q|) : ℝ) * (e/2*T)^2 ≤ q :=
    by simpa only [Rat.cast_natCast] using real_tail thin (mul_nonneg (half_pos he).le ht.le)
  have hz : μ.mass (fun g => ¬ |(n g : ℝ)/T - a| ≤ e) ≤
      μ.mass (fun g => (e/2*T) ≤ |(n g : ℝ) - q|) :=
    μ.mono fun g bad => le_of_not_ge fun h => bad (normalize ht h fit)
  apply (Rat.cast_le.mpr hz).trans
  apply (le_div_iff₀ ht).mpr
  rw [scaleCost,le_div_iff₀ (sq_pos_of_pos (half_pos he))]
  apply le_trans _ hi
  rw [le_div_iff₀ ht]
  linarith only [le]

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.thin_spread
#print axioms ECPoints.Curve.Sampling.Moments.Counts.thin_tests
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Thin.cost
