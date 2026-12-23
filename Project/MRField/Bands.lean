import MRField.Diverge
import MRField.Truncate

/-!
# Harmonic weights on doubly exponential bands

For counting primes in random conductors we need only two-sided
Chebyshev bounds. Each band between H^(2^i) and its square contributes
between two positive constants to the reciprocal mass.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRField.Euler
open Finset Real Filter
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {A c H X : ℝ}

def edge (H : ℝ) (i : ℕ) := H ^ (2 ^ i : ℕ)

theorem edge_sq (H : ℝ) (i : ℕ) : edge H (i+1) = edge H i ^ 2 := by
  rw [edge,edge,pow_succ (2:ℕ),pow_mul]

theorem edge_ge (hh : 1 ≤ H) (i : ℕ) : H ≤ edge H i :=
  le_self_pow₀ hh (by positivity : (2 : ℕ)^i ≠ 0)

theorem edge_strict (hh : 1 < H) : StrictMono (edge H) :=
  fun _ _ h => pow_lt_pow_right₀ hh (pow_lt_pow_right₀ one_lt_two h)

theorem edge_unbounded (hh : 1 < H) : Tendsto (edge H) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hh).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ)))

theorem below_mono (q : V → ℝ) (D : Finset V) {x y : ℝ} (h : x ≤ y) :
    below q D x ⊆ below q D y :=
  fun _ hv => mem_below.mpr ⟨(mem_below.mp hv).1,(mem_below.mp hv).2.trans h⟩

def between (q : V → ℝ) (D : Finset V) (x y : ℝ) := below q D y \ below q D x

theorem mem_between {v : V} {x y : ℝ} :
    v ∈ between q D x y ↔ v ∈ D ∧ x < q v ∧ q v ≤ y := by
  rw [between,Finset.mem_sdiff,mem_below,mem_below,← not_le]
  tauto

theorem reciprocal_nonneg (u : Upper q w D A) : 0 ≤ reciprocal q w D :=
  sum_nonneg fun v hv => div_nonneg (u.nonneg _ hv) (u.positive v).le

theorem reciprocal_mono (u : Upper q w D A) {E : Finset V} (hs : E ⊆ D) :
    reciprocal q w E ≤ reciprocal q w D :=
  sum_le_sum_of_subset_of_nonneg hs fun v hv _ =>
    div_nonneg (u.nonneg _ hv) (u.positive v).le

theorem interval {x y : ℝ} (h : x ≤ y) :
    reciprocal q w (between q D x y) =
      reciprocal q w (below q D y) - reciprocal q w (below q D x) :=
  sum_sdiff_eq_sub (below_mono _ _ h)

namespace Upper
variable (u : Upper q w D A)
include u

theorem upper_band (hy : 2 ≤ X) :
    reciprocal q w (between q D X (X^2)) ≤ 2 * slope A := by
  let E := between q D X (X^2)
  have hE : E ⊆ D := fun _ h => (mem_between.mp h).1
  have hz : 1 < X := one_lt_two.trans_le hy
  have h : log X * reciprocal q w E ≤ logDerivative q w E := by
    rw [reciprocal,logDerivative,mul_sum]
    apply sum_le_sum
    intro v hv
    have := (mem_between.mp hv).2.1
    have he := mul_le_mul_of_nonneg_left (log_le_log (zero_lt_one.trans hz) this.le)
      (div_nonneg (u.nonneg v (hE hv)) (u.positive v).le)
    convert he using 1 <;> ring
  apply le_of_mul_le_mul_left _ (log_pos hz)
  refine h.trans (((u.sub hE).derivative (by nlinarith : 2 ≤ X^2)
    (fun _ hv => (mem_between.mp hv).2.2)).trans ?_)
  rw [log_pow,Nat.cast_ofNat]
  unfold slope
  exact le_of_eq (by ring)

theorem lower_band (hh : 1 < H) (hc : 0 < c) (ha : 2 * A ≤ c * H) (i : ℕ)
    (hl : ∀ y, H ≤ y → y ≤ edge H (i+1) → c * y ≤ theta q w D y) :
    c / 4 ≤ log H * reciprocal q w (between q D (edge H i) (edge H (i+1))) := by
  let r := (2:ℕ)^i
  have hr : 0 < r := by unfold r; positivity
  let F := fun j => reciprocal q w (below q D (H ^ (r+j : ℕ)))
  have step (j : ℕ) (hj : j < r) : c / 2 * (1 / (r + r : ℝ)) ≤
      log H * (F (j+1) - F j) := by
    have ineq : c / 2 * (1 / (r+r : ℝ)) ≤ c / 2 * (1 / ((↑(r+j) : ℝ)+1)) := by
      apply mul_le_mul_of_nonneg_left _ (half_pos hc).le
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : r+j+1 ≤ r+r))
    apply ineq.trans (u.shell hh ha (r+j) ?_)
    apply hl
    · exact le_self_pow₀ hh.le (by omega)
    apply pow_le_pow_right₀ hh.le
    rw [pow_succ (2:ℕ),mul_two]
    change r+j+1 ≤ r+r
    omega
  have hs := sum_le_sum (s := range r) (fun j hj => step j (mem_range.mp hj))
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_range_sub] at hs
  rw [interval ((edge_strict hh).monotone (Nat.le_succ i))]
  have e : (r:ℝ) * (c / 2 * (1 / (r+r : ℝ))) = c / 4 := by
    have hr' : 0 < (r:ℝ) := by positivity
    rw [← two_mul]
    field_simp
    norm_num
  rw [e] at hs
  have r' : r+r = 2^(i+1) := by rw [pow_succ,mul_two]
  simp only [F,r',Nat.add_zero] at hs
  exact hs

end Upper
end MRField.Euler
#print axioms MRField.Euler.Upper.lower_band
