import MRChecks.Balance
import MRChecks.Tight
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-!
# Balanced orders, barriers and uniform decay

R is the positive slope of the barrier. The outside score is bounded
by R times the length. Split steps have proportion at least 4R.
One order produces the prefix bound on score and the exponential
product bound simultaneously for every submodule.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Quotas
open Finset Real MRChecks.Balance
open scoped BigOperators

structure Bounds where
  D : ℝ
  M : ℝ
  R : ℝ
  dpos : 0 ≤ D
  mpos : 0 ≤ M
  rpos : 0 < R
  depth : ℕ
  branches : ℕ

def slack (P : Bounds) (b : ℕ) := b * (4 * P.D)
def ceiling (P : Bounds) (b : ℕ) := P.M + 2 * P.D + slack P b + P.R

def constants (P : Bounds) (b : ℕ) : Tight.Constants where
  C := exp (slack P b)
  K := exp (ceiling P b)
  q := exp (-P.R)
  d := P.depth
  L := P.branches
  pc := (exp_pos _).le
  pk := (exp_pos _).le
  pq := (exp_pos _).le
  decay := exp_lt_one_iff.mpr (neg_neg_of_pos P.rpos)

def barrier (P : Bounds) (n i : ℕ) : ℝ := P.R * ((n:ℝ) - i)
def tolerance (P : Bounds) := exp (-(2 * P.D)) * (exp P.R - 1)
def multiplier (P : Bounds) (z : ℝ) := exp (z + 2 * P.R)

variable (P : Bounds)

theorem tol_pos : 0 < tolerance P :=
  mul_pos (exp_pos _) (sub_pos.mpr (one_lt_exp_iff.mpr P.rpos))

theorem tested (z : ℝ) (h : |z| ≤ P.D) :
    exp (z + P.R) + exp (P.D + P.R) * tolerance P ≤ multiplier P z := by
  have c : exp (P.D + P.R) * exp (-(2 * P.D)) ≤ exp (z + P.R) := by
    rw [← exp_add,exp_le_exp]
    linarith [(abs_le.mp h).1]
  unfold tolerance multiplier
  rw [← mul_assoc]
  apply (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right c (sub_nonneg.mpr (one_lt_exp_iff.mpr P.rpos).le))).trans
  rw [mul_sub, mul_one, ← exp_add, show z + P.R + P.R = z + 2 * P.R by ring]
  exact le_of_eq (by ring)

variable {I H : Type} [Fintype I] (N : I → ℕ)
    (score : H → I → ℝ) (split : I → ℝ) (outside : H → ℝ)

def net (score : H → I → ℝ) (split : I → ℝ) (U : H) (i : I) := score U i - split i

/-- The arithmetic inputs concern totals at a maximizing lattice, not
the path of partial sums. -/
structure Totals : Prop where
  more : 0 < size N
  bounded : ∀ U a, |score U a| ≤ P.D
  bounded_net : ∀ U a, |net score split U a| ≤ P.D
  sparse : ∀ U, |outside U| ≤ P.R * size N
  best : ∀ U, outside U + ∑ a, (N a:ℝ) * score U a ≤ 0
  plenty : 4 * P.R * size N ≤ ∑ a, (N a:ℝ) * split a

def factor (P : Bounds) (score : H → I → ℝ) (split : I → ℝ)
    (f : ℕ → I) (U : H) (i : ℕ) := multiplier P (net score split U (f i))

structure Good (f : ℕ → I) : Prop where
  level : ∀ U i, i ≤ size N →
    outside U + ∑ t ∈ range i, score U (f t) ≤
      slack P (Fintype.card I) + barrier P (size N) i
  products : ∀ U j, j ≤ size N → ∀ i ≤ j,
    (∏ t ∈ Ico i j, factor P score split f U t) ≤
      exp (slack P (Fintype.card I)) * (exp (-P.R))^(j-i)

theorem barrier_bound {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) {x y b c : ℝ}
    (small : x ≤ P.R * n) (best : x+y ≤ 0) (err : b - i / (n:ℝ) * y ≤ c) :
    x+b ≤ c + barrier P n i := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have le : i / (n:ℝ) ≤ 1 := (div_le_one pos).mpr (by exact_mod_cast hi)
  have ub := mul_le_mul_of_nonneg_left small (sub_nonneg.mpr le)
  have total := mul_le_mul_of_nonneg_left best (by positivity : 0 ≤ i / (n:ℝ))
  have eq : (1 - i / (n:ℝ)) * (P.R * n) = barrier P n i := by
    unfold barrier
    field_simp
  rw [eq] at ub
  linarith

theorem decay_bound {n i j : ℕ} (hn : 0 < n) (ij : i ≤ j) (v : ℕ → ℝ)
    {y c : ℝ} (total : y ≤ -(3*P.R) * n)
    (err : (∑ t ∈ Ico i j, v t) - ((j:ℝ) - i) / n * y ≤ c) :
    (∏ t ∈ Ico i j, multiplier P (v t)) ≤ exp c * (exp (-P.R))^(j-i) := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have jp : 0 ≤ (j:ℝ) - i := sub_nonneg.mpr (by exact_mod_cast ij)
  have h := mul_le_mul_of_nonneg_left total (div_nonneg jp pos.le)
  rw [mul_left_comm,div_mul_cancel₀ _ pos.ne'] at h
  unfold multiplier
  rw [← Real.exp_sum, ← Real.exp_nat_mul, ← exp_add, exp_le_exp,
    sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub ij]
  linarith

theorem order [DecidableEq I] [Nonempty I] (h : Totals P N score split outside) :
    ∃ f, count f (size N) = N ∧ Good P N score split outside f := by
  obtain ⟨f,eq,ok⟩ := exists_order N h.more
  refine ⟨f,eq,?_,?_⟩
  · intro U i hi
    have ub := (abs_le.mp (ok 0 i (Nat.zero_le _) hi (score U) P.D (h.bounded U))).2
    simp only [Nat.cast_zero,sub_zero,Nat.Ico_zero_eq_range] at ub
    exact barrier_bound P h.more hi (abs_le.mp (h.sparse U)).2 (h.best U) ub
  · intro U j hj i ij
    have total : (∑ a, (N a:ℝ) * net score split U a) ≤ -(3*P.R) * size N := by
      simp_rw [net,mul_sub,sum_sub_distrib]
      linarith [h.plenty,h.best U,(abs_le.mp (h.sparse U)).1]
    exact decay_bound P h.more ij _ total
      (abs_le.mp (ok i j ij hj _ _ (h.bounded_net U))).2

end MRChecks.Quotas
#print axioms MRChecks.Quotas.order
#print axioms MRChecks.Quotas.tested
