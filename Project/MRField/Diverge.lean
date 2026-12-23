import MRField.Cheb
import Mathlib.Analysis.PSeries

/-!
# Uniform divergence from a two-sided Chebyshev bound
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Euler
open Finset Real
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {X : ℝ}

open Filter
variable {A c H R : ℝ}

def reciprocal (q w : V → ℝ) (D : Finset V) := ∑ v ∈ D, w v / q v

theorem Upper.shell (u : Upper q w D A) (hh : 1 < H)
    (ha : 2 * A ≤ c * H) (j : ℕ)
    (lo : c * H^(j+1) ≤ theta q w D (H^(j+1))) :
    c / 2 * (1 / ((j : ℝ)+1)) ≤ log H *
    (reciprocal q w (below q D (H^(j+1))) - reciprocal q w (below q D (H^j))) := by
  let Y := H^(j+1)
  let E := below q D Y
  let T := below q D (H^j)
  have hp : 0 < H := zero_lt_one.trans hh
  have hy : 0 < Y := pow_pos hp _
  have hle : H^j ≤ Y := pow_le_pow_right₀ hh.le (Nat.le_succ j)
  have ht : T ⊆ E := fun v h => mem_below.mpr
    ⟨(mem_below.mp h).1,(mem_below.mp h).2.trans hle⟩
  have low : c / 2 * Y ≤ theta q w D Y - theta q w D (H^j) := by
    have h₁ := u.bound (H^j) (pow_pos hp j)
    have h₂ := mul_le_mul_of_nonneg_right ha (pow_pos hp j).le
    unfold Y
    rw [pow_succ] at lo ⊢
    linarith
  have high : theta q w D Y - theta q w D (H^j) ≤ Y * log Y *
      (reciprocal q w E - reciprocal q w T) := by
    unfold theta reciprocal
    rw [← sum_sdiff_eq_sub ht,← sum_sdiff_eq_sub ht,mul_sum]
    apply sum_le_sum
    intro v hv
    obtain ⟨hd,hv'⟩ := mem_below.mp (mem_sdiff.mp hv).1
    calc
      _ = q v * log (q v) * (w v / q v) := by have := u.positive v; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hv' (log_le_log (u.positive v) hv') (log_nonneg (u.one v)) hy.le)
        (div_nonneg (u.nonneg v hd) (u.positive v).le)
  have h := low.trans high
  have e : log Y = ((j:ℝ)+1) * log H := by simp [Y,log_pow]
  rw [e] at h
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < (j:ℝ)+1)]
  apply le_of_mul_le_mul_left _ hy
  change Y * _ ≤ Y * (log H * (reciprocal q w E - reciprocal q w T) * _)
  linarith

theorem Upper.shells (u : Upper q w D A) (hh : 1 < H)
    (ha : 2 * A ≤ c * H) (n : ℕ)
    (lo : ∀ y, H ≤ y → y ≤ H^n → c * y ≤ theta q w D y) :
    c / 2 * (∑ j ∈ range n, 1 / ((j:ℝ)+1)) ≤
      log H * reciprocal q w (below q D (H^n)) := by
  induction n with
  | zero =>
    have he : below q D 1 = ∅ := eq_empty_of_forall_notMem fun v h =>
      (u.size v).not_ge (mem_below.mp h).2
    simp [he,reciprocal]
  | succ j ih =>
    have h := u.shell hh ha j (lo _ (le_self_pow₀ hh.le (by omega)) le_rfl)
    have i := ih (fun y hy hy' => lo y hy
      (hy'.trans (pow_le_pow_right₀ hh.le (Nat.le_succ _))))
    rw [sum_range_succ]
    linarith

theorem divergent (q w : V → ℝ) (A : ℝ) (hc : 0 < c) (x K : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ D : Finset V, Upper q w D A →
      (∀ y, x ≤ y → y ≤ R → c * y ≤ theta q w D y) →
      K ≤ reciprocal q w D := by
  let H := max (max x 2) (2 * A / c)
  have hH : 1 < H := one_lt_two.trans_le ((le_max_right _ _).trans (le_max_left _ _))
  have hx : x ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have hh : 2 * A ≤ c * H := (div_le_iff₀' hc).mp (le_max_right _ _)
  obtain ⟨n,hn⟩ := ((Real.tendsto_sum_range_one_div_nat_succ_atTop).eventually
    (eventually_ge_atTop (log H * K / (c / 2)))).exists
  refine ⟨H^n,one_le_pow₀ hH.le,fun D u h => ?_⟩
  have a := u.shells hH hh n (fun y hi => h y (hx.trans hi))
  apply le_of_mul_le_mul_left _ (log_pos hH)
  exact (((div_le_iff₀' (half_pos hc)).mp hn).trans a).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun v hv _ => div_nonneg (u.nonneg v hv) (u.positive v).le)) (log_pos hH).le)

end MRField.Euler
