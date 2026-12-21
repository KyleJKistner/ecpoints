import Bridge.Weights

/-!
# Explicit mixing to the parity-conditioned law

The distribution is given by the convergent weights of Bridge.Weights.
The test functions are rational, as in the archive's finite comparisons,
and the comparison with the infinite sum is made over the reals.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ECPoints.Mixing
open Selmer.WidthTwo

def integrate (q : ℝ) (e : ℕ) (f : ℕ → ℚ) : ℝ := ∑' n, weight q e n * (f n : ℝ)
def law (q : ℝ) (e : ℕ) (f : ℕ → ℚ) : ℝ := integrate q e f / total q e

variable {q : ℝ} (hq : 2 ≤ q) {f : ℕ → ℚ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)

include hf in
private theorem bounded {a : ℕ → ℝ} (hs : Summable a) (ha : ∀ i, 0 ≤ a i) (g : ℕ → ℕ) :
    Summable (fun i => a i * (f (g i) : ℝ)) := by
  apply Summable.of_nonneg_of_le _ _ hs
  · intro i
    exact mul_nonneg (ha i) (by exact_mod_cast (hf (g i)).1)
  · intro i
    exact mul_le_of_le_one_right (ha i) (by exact_mod_cast (hf (g i)).2)

include hq hf

theorem integrable (e : ℕ) : Summable (fun i => weight q e i * (f i : ℝ)) :=
  bounded hf (weight_sum hq e) (weight_nonneg hq e) id

private theorem ascending (e : ℕ) (g : ℕ → ℕ) :
    Summable (fun i => flux q e i * (f (g i) : ℝ)) :=
  bounded hf (flux_sum hq e) (fun i => (flux_bounds hq e i).1) g

private theorem descending (e : ℕ) (g : ℕ → ℕ) :
    Summable (fun i => (weight q e i - flux q e i) * (f (g i) : ℝ)) :=
  bounded hf ((weight_sum hq e).sub (flux_sum hq e))
    (fun i => sub_nonneg.mpr (flux_bounds hq e i).2) g

private theorem shift (e : ℕ) (g : ℕ → ℕ) :
    (∑' i, (weight q e i - flux q e i) * (f (g i) : ℝ)) =
      (∑' i, flux q (e+1) i * (f (g (i+1)) : ℝ)) := by
  rw [(descending hq hf e g).tsum_eq_zero_add]
  have hz : weight q e 0 - flux q e 0 = 0 := by simp [flux]
  rw [hz,zero_mul,zero_add]
  simp_rw [balance hq]

omit hq
variable {p : ℚ} (hp : 2 ≤ p)
local notation "Q" => (p : ℝ)
include hp

theorem stationary (e : ℕ) : integrate Q e (P p f) = integrate Q (e+1) f := by
  have hq : 2 ≤ Q := by exact_mod_cast hp
  have he (i : ℕ) : weight Q e i * (P p f i : ℝ) =
      flux Q e i * (f (i+1) : ℝ) + (weight Q e i - flux Q e i) * (f (i-1) : ℝ) := by
    unfold P flux
    push_cast
    ring
  have hh := shift hq hf (e+1) id
  rw [show e+1+1=e+2 by rfl,flux_periodic] at hh
  simp only [id_eq] at hh
  unfold integrate
  simp_rw [he]
  rw [(ascending hq hf e (·+1)).tsum_add (descending hq hf e (·-1)),← hh,
    shift hq hf e (·-1)]
  simp only [Nat.add_sub_cancel]
  rw [← (descending hq hf (e+1) (fun x => x)).tsum_add (ascending hq hf (e+1) (fun x => x))]
  apply tsum_congr
  intro i
  ring

theorem evolution (e n : ℕ) :
    integrate Q e ((P p)^[n] f) = integrate Q (e+n) f := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',stationary (unit_interval (by linarith : 1 < p) hf n) hp,
      ih,show e+1+n=e+(n+1) by omega]

omit hf hp in
private theorem sum_bound {A B : ℕ → ℝ} (hb : Summable B) (hab : ∀ j, |A j| ≤ B j) :
    |∑' j, A j| ≤ ∑' j, B j := by
  have hs : Summable fun j => ‖A j‖ := Summable.of_nonneg_of_le (fun j => norm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using hab) hb
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (by simpa only [Real.norm_eq_abs] using hab) hb)

omit hp in
include hq in
theorem average_bound (i : ℕ) {D : ℝ}
    (diff : ∀ j, i%2 = j%2 → |(f i : ℝ) - f j| ≤ (q^i + q^j)/D) :
    |(f i : ℝ) - law q i f| ≤ (q^i + q+1)/D := by
  have hs := weight_sum hq i
  have hm := moment_sum hq i
  have hc := (hs.mul_right (q^i)).add hm
  let A (j : ℕ) := weight q i j * (f i : ℝ) - weight q i j * (f j : ℝ)
  let B (j : ℕ) := (weight q i j * q^i + weight q i j * q^j) * D⁻¹
  have hb : Summable B := hc.mul_right _
  have hab (j : ℕ) : |A j| ≤ B j := by
    by_cases he : i%2 = j%2
    · dsimp [A,B]
      rw [← mul_sub,abs_mul,abs_of_nonneg (weight_nonneg hq _ _),← mul_add,mul_assoc,
        ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (diff j he) (weight_nonneg hq _ _)
    · simp [A,B,weight,Ne.symm he]
  have hu := sum_bound hb hab
  unfold A B at hu
  rw [(hs.mul_right (f i : ℝ)).tsum_sub (integrable hq hf i),tsum_mul_right,
    tsum_mul_right,(hs.mul_right (q^i)).tsum_add hm,tsum_mul_right,moment hq i] at hu
  have ht := total_pos hq i
  apply le_of_mul_le_mul_left _ ht
  rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht]
  rw [law,mul_sub,mul_div_cancel₀ _ ht.ne']
  change |total q i * (f i : ℝ) - integrate q i f| ≤
    total q i * ((q^i+q+1)/D)
  exact hu.trans (le_of_eq (by unfold total; ring))

omit hf hp in
include hq in
theorem total_shift (e n : ℕ) : total q (e+n) = total q e := by
  induction n with
  | zero => rfl
  | succ n ih => exact (equal_total hq (e+n)).trans ih

/-- A nonasymptotic bound for all tests with values in [0,1].
After n steps the comparison law has the parity of i+n. -/
theorem convergence (i n : ℕ) :
    |((P p)^[n] f i : ℝ) - law Q (i+n) f| ≤
      (Q^i + Q + 1) / ((Q^2-1)*Q^n) := by
  have hq : 2 ≤ Q := by exact_mod_cast hp
  have h₁ : 1 < p := by linarith
  have h₂ : 0 < p := by linarith
  have he : law Q (i+n) f = law Q i ((P p)^[n] f) := by
    rw [law,law,evolution hf hp,total_shift hq]
  rw [he]
  apply average_bound hq (unit_interval h₁ hf n) i
  intro j hj
  have hd := distance h₁ hf n hj.symm
  have hn : 0 < p^2-1 := by nlinarith
  have ht : |p^i - p^j| ≤ p^i+p^j := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg,abs_of_pos (pow_pos h₂ _),
      abs_of_pos (pow_pos h₂ _)])
  have h := hd.trans (div_le_div_of_nonneg_right ht (by positivity))
  exact_mod_cast h

end ECPoints.Mixing
#print axioms ECPoints.Mixing.evolution
#print axioms ECPoints.Mixing.convergence
