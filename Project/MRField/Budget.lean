import MRField.Intervals

/-!
# Space for the short-interval estimates

The field degree, deleted-prime cost, and group size can all grow
exponentially in the number of bands. The log of every varied norm
dominates each constant times the number of bands.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRField.Euler
open Finset Real Filter
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {A c H X : ℝ}

namespace Budget

theorem two_pow {a x y : ℝ} {n : ℕ} (ha : 2 ≤ a) (hx : x ≤ a^n) (hy : y ≤ a^n) :
    x + y ≤ a^(n+1) := by
  have hp : 0 ≤ a := by linarith
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_left ha (pow_nonneg hp n)]

theorem one_pow_bound {a : ℝ} {n : ℕ} (ha : 2 ≤ a) : 1 ≤ a^n :=
  one_le_pow₀ (by linarith)

theorem polynomial {g d u C P r a : ℝ} (ha : 2 ≤ a)
    (hg : 1 ≤ g) (hd : 0 ≤ d) (hu : 0 ≤ u) (hc : 0 ≤ C) (hp : 0 ≤ P) (hr : 0 ≤ r)
    (hg' : g ≤ a) (hd' : d ≤ a) (hu' : u ≤ a) (hc' : C ≤ a) (hp' : P ≤ a) (hr' : r ≤ a)
    (n : ℕ) :
    4 * ((1+g)^n * g * (C+P) * (1 + g*d*(1+(u+P+r*log g)))) ≤
      a^(2*n+12) := by
  have ha' : 1 ≤ a := by linarith
  have ha₀ := zero_le_one.trans ha'
  have hg₀ := zero_le_one.trans hg
  have hlg := log_nonneg hg
  have hl : log g ≤ a := by linarith [log_le_sub_one_of_pos (zero_lt_one.trans_le hg)]
  have sum (x y : ℝ) (hx : x ≤ a) (hy : y ≤ a) : x+y ≤ a^2 :=
    two_pow (n := 1) ha (by simpa using hx) (by simpa using hy)
  have prod : r*log g ≤ a^2 := (mul_le_mul hr' hl hlg ha₀).trans_eq (sq a).symm
  have s₁ := two_pow ha (sum u P hu' hp') prod
  have s₂ := two_pow ha (one_pow_bound ha) s₁
  have s₃ : g*d*(1+(u+P+r*log g)) ≤ a^6 := by
    calc
      _ ≤ a*a*a^4 := by gcongr
      _ = _ := by ring
  have s₄ := two_pow ha (one_pow_bound ha) s₃
  have s₅ : 4 ≤ a^2 := by nlinarith
  calc
    _ ≤ a^2 * ((a^2)^n * a * a^2 * a^7) := by
      have := sum 1 g ha' hg'
      have := sum C P hc' hp'
      gcongr
    _ = _ := by ring

variable {H W Y : ℝ} {J i : ℕ}

theorem slope_limit (hh : 2 ≤ H) (hj : 0 < J) (D : ℝ) (hd : 0 ≤ D) :
    ∀ᶠ i : ℕ in atTop, D*i ≤ log (edge H (i/J)) := by
  have h₀ := log_pos (one_lt_two.trans_le hh)
  obtain ⟨m,hm⟩ := exists_nat_gt (D*J/log H)
  filter_upwards [(quotient_grows hj).eventually (eventually_ge_atTop (8+m))] with i hi
  change 8+m ≤ i/J at hi
  have hl : i ≤ (i/J+1)*J :=
    ((Nat.div_lt_iff_lt_mul hj).mp (Nat.lt_succ_self _)).le
  have he : (i/J+1)*m ≤ 2^(i/J) := by
    apply le_trans _ (growth_square _ (by omega : 8 ≤ i/J))
    rw [sq]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [edge,log_pow]
  calc
    _ ≤ D*↑((i/J+1)*J) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) hd
    _ = (↑(i/J:ℕ)+1) * (D*J) := by push_cast; ring
    _ ≤ (↑(i/J:ℕ)+1) * (m*log H) :=
      mul_le_mul_of_nonneg_left ((div_lt_iff₀ h₀).mp hm).le (by positivity)
    _ = ↑((i/J+1)*m) * log H := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) h₀.le

theorem budget (hh : 2 ≤ H) (hj : 0 < J) (hw : 1 ≤ W) (k : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ Y : ℝ, edge H (i/J) ≤ Y →
      (W^i)^k * exp (-log Y/8) ≤ width i^2 := by
  have hw₀ := zero_lt_one.trans_le hw
  have hw' := log_nonneg hw
  have h₂ := log_pos one_lt_two
  filter_upwards [slope_limit hh hj (8*(k*log W + 6*log 2)) (by positivity)] with i h Y hY
  have h₁ : 0 < edge H (i/J) := by
    have : 0 < H := by linarith
    unfold edge
    positivity
  have h' := h.trans (log_le_log h₁ hY)
  rw [← log_le_log_iff (by positivity) (by unfold width; positivity),
    log_mul (by positivity) (exp_pos _).ne',log_pow,log_pow,log_exp,width,
    log_pow,log_pow,log_inv,log_pow]
  push_cast
  linarith

end Budget
end MRField.Euler
#print axioms MRField.Euler.Budget.budget
