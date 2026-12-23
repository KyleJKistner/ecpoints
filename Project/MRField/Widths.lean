import MRField.Profile

/-!
# Relative widths of the prime intervals
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRField.Euler
open Finset Real Filter
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {A c H X : ℝ}
open scoped Topology
variable {L : V → Type} [∀ v, Fintype (L v)]
variable {T U M : ℝ} {J i : ℕ}

def width (i : ℕ) : ℝ := ((2:ℝ)^i)⁻¹ ^ 3

theorem width_pos (i : ℕ) : 0 < width i := by unfold width; positivity
theorem width_base (i : ℕ) : 1 < 1 + width i := lt_add_of_pos_right _ (width_pos _)

theorem growth_square (n : ℕ) (hn : 8 ≤ n) : (n+1)^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ (2:ℕ) n]
    nlinarith

theorem scales_above (hh : 2 ≤ H) (hj : 0 < J) :
    ∀ᶠ i : ℕ in atTop, 1 ≤ width i * edge H (i/J) := by
  filter_upwards [(quotient_grows hj).eventually (eventually_ge_atTop (8 + 3*J))]
    with i hi
  change 8 + 3*J ≤ i / J at hi
  have hl : i < (i/J+1)*J := (Nat.div_lt_iff_lt_mul hj).mp (Nat.lt_succ_self _)
  have he : i*3 ≤ 2^(i/J) := by
    apply le_trans _ (growth_square _ (by omega : 8 ≤ i/J))
    nlinarith
  rw [width,inv_pow,← pow_mul,edge,le_inv_mul_iff₀ (by positivity)]
  rw [mul_one]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he).trans
    (pow_le_pow_left₀ (by norm_num) hh _)

theorem inverse_decay :
    Tendsto (fun i : ℕ => ((2:ℝ)^i)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

theorem clock_cost (i : ℕ) : (i:ℝ) ≤ (2:ℝ)^i := by
  exact_mod_cast i.lt_two_pow_self.le

theorem round_bound (a : ℝ) (ha : 0 < a) :
    ∀ᶠ i : ℕ in atTop, ∀ r : ℕ, (r:ℝ) ≤ a*i → (1 + width i)^r ≤ 2 := by
  have he : Tendsto (fun i : ℕ => a * ((2:ℝ)^i)⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using (inverse_decay.pow 2).const_mul a
  filter_upwards [he.eventually (gt_mem_nhds (log_pos one_lt_two))] with i hi r hr
  apply (log_le_log_iff (pow_pos (zero_lt_one.trans (width_base i)) _) (by norm_num)).mp
  rw [log_pow]
  have hlog := log_le_sub_one_of_pos (zero_lt_one.trans (width_base i))
  rw [add_sub_cancel_left] at hlog
  apply le_trans _ hi.le
  apply (mul_le_mul (hr.trans (mul_le_mul_of_nonneg_left (clock_cost i) ha.le)) hlog
    (log_pos (width_base i)).le (by positivity)).trans
  unfold width
  exact le_of_eq (by field_simp)

theorem log_cap (hx : 0 < X) (hc : X ≤ edge H (i+1)) :
    log X ≤ 2 * log H * (2:ℝ)^i := by
  apply (log_le_log hx hc).trans
  rw [edge,log_pow,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  exact le_of_eq (by ring)

theorem sum_cap (u : Upper q w D A) (hq : ∀ v, 2 ≤ q v)
    (hh : 2 ≤ H) (hd : ∀ v ∈ D, q v ≤ edge H (i+2)) :
    reciprocal q w D ≤ (Upper.baseline A H + 6 * slope A) * (2:ℝ)^i := by
  have ha := u.pos
  have hp := zero_lt_one.trans (one_lt_two.trans_le hh)
  have hc : 0 < slope A := by unfold slope; positivity
  have ht : 0 < Upper.baseline A H := by unfold Upper.baseline; positivity
  have he : below q D (edge H (i+2)) = D := filter_true_of_mem (fun v hv => hd v hv)
  have h := u.high_clock hh hq (i+2)
  rw [he,Nat.cast_add,Nat.cast_ofNat] at h
  have hb : (1:ℝ) ≤ 2^i := one_le_pow₀ one_le_two
  apply h.trans
  nlinarith [clock_cost i]

end MRField.Euler
#print axioms MRField.Euler.scales_above
#print axioms MRField.Euler.round_bound
