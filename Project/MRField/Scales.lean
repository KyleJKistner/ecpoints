import MRField.Control

/-!
# A clock for the number of prime factors
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRField.Euler
open Finset Real Filter
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {A c H X : ℝ}

theorem level_exists (hh : 1 < H) (X : ℝ) : ∃ i : ℕ, X < edge H (i+1) := by
  obtain ⟨i,hi⟩ := ((edge_unbounded hh).eventually (eventually_gt_atTop X)).exists
  exact ⟨i,hi.trans ((edge_strict hh) (Nat.lt_succ_self i))⟩

def depth (H X : ℝ) : ℕ :=
  if hh : 1 < H then Nat.find (level_exists hh X) else 0

theorem depth_lt (hh : 1 < H) (X : ℝ) : X < edge H (depth H X + 1) := by
  rw [depth,dite_eq_left hh]
  exact Nat.find_spec (level_exists hh X)

theorem index_le (hh : 1 < H) {i : ℕ} (hi : edge H i ≤ X) : i ≤ depth H X :=
  Nat.le_of_lt_succ ((edge_strict hh).lt_iff_lt.mp (hi.trans_lt (depth_lt hh X)))

theorem edge_le (hh : 1 < H) (hx : H ≤ X) : edge H (depth H X) ≤ X := by
  by_cases h : depth H X = 0
  · simpa [h,edge] using hx
  have hi := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)
  by_contra! hl
  have hb : X < edge H (depth H X - 1 + 1) := hi.symm ▸ hl
  have hz : depth H X ≤ depth H X - 1 := by
    conv_lhs => rw [depth,dite_eq_left hh]
    exact Nat.find_min' (level_exists hh X) hb
  omega

theorem depth_tendsto (hh : 1 < H) : Tendsto (depth H) atTop atTop :=
  tendsto_atTop.2 fun i =>
    (eventually_ge_atTop _).mono fun _ hx => index_le hh (i := i) hx

theorem scaled_edge (hh : 1 < H) {T : ℝ} (ht : T ≤ H) (hx : 0 ≤ X) :
    T * X ≤ edge H (depth H X + 2) := by
  rw [edge_sq,sq]
  exact mul_le_mul (ht.trans (edge_ge hh.le _)) (depth_lt hh X).le hx
    ((zero_lt_one.trans hh).le.trans (edge_ge hh.le _))

namespace Upper
variable (u : Upper q w D A)
include u

theorem low_clock (hh : 1 < H) (hc : 0 < c) (ha : 2 * A ≤ c * H) (i : ℕ)
    (hl : ∀ y, H ≤ y → y ≤ edge H i → c * y ≤ theta q w D y) :
    c / (4 * log H) * i ≤ reciprocal q w D := by
  have ho := (edge_strict hh).monotone
  have hh' := log_pos hh
  have h : c/4 * i ≤ log H * reciprocal q w (below q D (edge H i)) := by
    induction i with
    | zero =>
      rw [Nat.cast_zero,mul_zero]
      exact mul_nonneg hh'.le (reciprocal_nonneg (u.sub (filter_subset _ _)))
    | succ i ih =>
      have he := u.lower_band hh hc ha i hl
      rw [interval (ho (Nat.le_succ i))] at he
      have := ih (fun y hy hy' => hl y hy (hy'.trans (ho (Nat.le_succ i))))
      rw [Nat.cast_succ]
      linarith
  apply le_trans _ (reciprocal_mono u (show below q D (edge H i) ⊆ D from filter_subset _ _))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

def baseline (A H : ℝ) : ℝ := A*H/log 2

theorem high_clock (hh : 2 ≤ H) (hq : ∀ v, 2 ≤ q v) (i : ℕ) :
    reciprocal q w (below q D (edge H i)) ≤ baseline A H + 2 * slope A * i := by
  have hh' := one_lt_two.trans_le hh
  induction i with
  | zero =>
    simp only [edge,pow_zero,pow_one,Nat.cast_zero,mul_zero,add_zero,baseline]
    rw [le_div_iff₀ (log_pos one_lt_two)]
    apply le_trans _ (u.bound H (zero_lt_one.trans hh'))
    rw [reciprocal,sum_mul]
    apply sum_le_sum
    intro v hv
    have hn := u.nonneg v (mem_below.mp hv).1
    exact mul_le_mul (div_le_self hn (u.one v))
      (log_le_log (by norm_num) (hq v)) (log_nonneg (by norm_num)) hn
  | succ i ih =>
    have he := u.upper_band (hh.trans (edge_ge hh'.le i))
    rw [← edge_sq,interval ((edge_strict hh').monotone (Nat.le_succ i))] at he
    rw [Nat.cast_succ]
    linarith

end Upper
end MRField.Euler
#print axioms MRField.Euler.Upper.low_clock
#print axioms MRField.Euler.Upper.high_clock
