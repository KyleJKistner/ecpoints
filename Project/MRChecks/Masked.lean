import MRChecks.Box
import MRChecks.Fiber
import Mathlib.Tactic.Linarith

/-!
# Passage from the finite masked experiment to exact vanishing

The common uniform alphabet may encode arbitrary finite rational background
data at a spare index. Project the other copies into their conditional option
sets by maps depending on that background. In particular the alphabet need
not stay fixed when the approximation error goes to zero.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.Masked

open Finset MRChecks.Box
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

/-- One finite test, with only one centered reading singled out in the
doubled product. The other factors may be signed. -/
structure Trial (p : ℕ) [Fact p.Prime] where
  I : Type
  A : Type
  [fI : Fintype I]
  [dI : DecidableEq I]
  [fA : Fintype A]
  [nA : Nonempty A]
  dirs : List I
  uniq : dirs.Nodup
  f : State I A → ℝ
  w : I → State I A → ℝ
  replicated : ∀ i ∈ dirs, Skips f (i,true)
  fresh : ∀ i ∈ dirs, ∀ j ∈ dirs, Skips (w i) (j,true)
  missed : ∀ i ∈ dirs, Skips (w i) (i,false)
  bounded : ∀ i ∈ dirs, ∀ x, |w i x| ≤ 1
  label : State I A → ZMod p
  residual : State I A → ℝ
  factor : ∀ x, cube f dirs x =
    (if label x = 0 then residual x else 0) - residual x / p

attribute [instance] Trial.fI Trial.dI Trial.fA Trial.nA

def correlation (T : Trial p) :=
  𝔼 x, T.f x * ∏ i ∈ T.dirs.toFinset, T.w i x

def marginal (T : Trial p) (a : ZMod p) :=
  𝔼 x, if T.label x = a then T.residual x else 0

theorem partition (T : Trial p) :
    ∑ a, marginal T a = 𝔼 x, T.residual x := by
  unfold marginal
  rw [← expect_sum_comm]
  simp

theorem doubled (T : Trial p) :
    (correlation T) ^ (2 ^ T.dirs.length) ≤ marginal T 0 - 𝔼 a, marginal T a := by
  apply le_trans (remove_masks T.dirs T.uniq T.f T.w T.replicated T.fresh T.missed T.bounded)
  simp only [T.factor, expect_sub_distrib, ← expect_div]
  rw [Fintype.expect_eq_sum_div_card (marginal T),partition,ZMod.card]
  exact le_rfl

/-- If each signed marginal is within ε of one from a finite permutation
model, the doubled average is at most 2ε, independently of the alphabet. -/
theorem estimate (T : Trial p) (M : Fiber.Model p) {ε : ℝ}
    (h : ∀ a, |marginal T a - Fiber.mass M a| ≤ ε) :
    (correlation T) ^ (2 ^ T.dirs.length) ≤ 2 * ε := by
  refine (doubled T).trans ?_
  have lo : Fiber.mass M 0 - ε ≤ 𝔼 a, marginal T a := by
    apply Finset.le_expect univ_nonempty
    intro a _
    rw [Fiber.equal M a]
    linarith [(abs_le.mp (h a)).1]
  linarith [(abs_le.mp (h 0)).2]

/-- Only the number of doubled directions is held fixed. Both the trial and
the model can depend on ε. The approximation of the marginals is a separate
arithmetic assertion for each cylinder. -/
def approximated (p : ℕ) [Fact p.Prime] (x : ℝ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∃ (T : Trial p) (M : Fiber.Model p),
    T.dirs.length = d ∧ |x - correlation T| ≤ ε ∧
    ∀ a, |marginal T a - Fiber.mass M a| ≤ ε

theorem vanishes {x : ℝ} (h : approximated p x) : x = 0 := by
  by_contra hn
  obtain ⟨d,hd,h⟩ := h
  have pos := half_pos (abs_pos.mpr hn)
  let b := (|x|/2) ^ (2 ^ d)
  have bp : 0 < b := pow_pos pos _
  have b4 : (0 : ℝ) < b / 4 := by linarith
  let ε := min (|x|/2) (b/4)
  obtain ⟨T,M,hlen,close,dist⟩ := h ε (lt_min pos b4)
  have diff := close.trans (min_le_left _ _)
  have low : |x| / 2 ≤ |correlation T| := by
    have tri := abs_add_le (x - correlation T) (correlation T)
    rw [sub_add_cancel] at tri
    linarith
  have hbot : b ≤ |correlation T| ^ (2 ^ d) := pow_le_pow_left₀ pos.le low _
  have ev : Even (2 ^ d) := Even.pow_of_ne_zero even_two hd.ne'
  rw [ev.pow_abs] at hbot
  have htop := estimate T M dist
  rw [hlen] at htop
  have h4 : ε ≤ b/4 := min_le_right _ _
  linarith

end MRChecks.Masked
#print axioms MRChecks.Masked.vanishes
