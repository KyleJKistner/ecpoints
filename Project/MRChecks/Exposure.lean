import MRChecks.Drift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# The residual estimate for finite prime experiments

Use z(U,i) = 2^(dimension at step i minus its barrier), set to zero
once a failed support test has killed the history. Each experiment here
has its initial data fixed. Future primes are part of the sample; a
finite partition records the past at a given time.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Exposure

open Finset
variable {Ω : Type}

def total (s : Finset Ω) (w z : Ω → ℝ) := ∑ x ∈ s, w x * z x

/-- In the large-dimension case all failures of the localization test
cost at most G times the previous normalized moment. Outside the failure
set they cost at most g times it. The failure probability is conditional
on the past, before any further killing. -/
structure Tested [DecidableEq Ω] (s : Finset Ω) (w z z' : Ω → ℝ) (a : ℝ) where
  m : ℝ
  seen : ∀ x ∈ s, z x = m
  pos : 0 ≤ m
  g : ℝ
  G : ℝ
  ε : ℝ
  fail : Finset Ω
  good : ∀ x ∈ s, x ∉ fail → z' x ≤ g * m
  all : ∀ x ∈ s, z' x ≤ G * m
  gpos : 0 ≤ g
  Gpos : 0 ≤ G
  cost : g + G * ε ≤ a
  small : (∑ x ∈ s, if x ∈ fail then w x else 0) ≤ ε * ∑ x ∈ s, w x

theorem localized [DecidableEq Ω] {s : Finset Ω} {w z z' : Ω → ℝ} {a : ℝ}
    (pos : ∀ x, 0 ≤ w x) (t : Tested s w z z' a) :
    total s w z' ≤ a * total s w z := by
  have bound (x) (hx : x ∈ s) :
      w x * z' x ≤ t.g * t.m * w x + t.G * t.m * (if x ∈ t.fail then w x else 0) := by
    by_cases h : x ∈ t.fail
    · rw [ite_eq_left h,mul_comm (w x)]
      exact (mul_le_mul_of_nonneg_right (t.all x hx) (pos x)).trans
        (le_add_of_nonneg_left (mul_nonneg (mul_nonneg t.gpos t.pos) (pos x)))
    rw [ite_eq_right h,mul_zero,add_zero,mul_comm (w x)]
    exact mul_le_mul_of_nonneg_right (t.good x hx h) (pos x)
  have eq : total s w z = (∑ x ∈ s, w x) * t.m := by
    rw [total,sum_mul]
    exact sum_congr rfl fun x hx => by rw [t.seen x hx]
  have comp := sum_le_sum bound
  rw [sum_add_distrib,← mul_sum,← mul_sum] at comp
  rw [eq]
  apply comp.trans
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left t.small (mul_nonneg t.Gpos t.pos)))
  apply le_trans _ (mul_le_mul_of_nonneg_right t.cost
    (mul_nonneg (sum_nonneg (fun x _ => pos x)) t.pos))
  exact le_of_eq (by ring)

variable {H : Type} [Fintype Ω] [DecidableEq Ω]

/-- On each history cell there is a choice between testing and a
pointwise bound by proper subspaces or the deterministic barrier. -/
def Transition (w z z' : Ω → ℝ) (a K : ℝ) (sub : Finset H) (u : H → Ω → ℝ) :=
  ∃ (I : Type) (_f : Fintype I) (_d : DecidableEq I) (history : Ω → I),
    ∀ j : I, let s := Finset.univ.filter (fun x => history x = j)
             (∀ x ∈ s, z' x ≤ K * (1 + ∑ V ∈ sub, u V x)) ∨ Nonempty (Tested s w z z' a)

theorem conditional {w z z' : Ω → ℝ} {a K : ℝ} {sub : Finset H} {u : H → Ω → ℝ}
    (pw : ∀ x, 0 ≤ w x) (pz : ∀ x, 0 ≤ z x) (pu : ∀ V x, 0 ≤ u V x)
    (pa : 0 ≤ a) (pk : 0 ≤ K) (mass : (∑ x, w x) ≤ 1)
    (step : Transition w z z' a K sub u) :
    total univ w z' ≤ a * total univ w z + K * (1 + ∑ V ∈ sub, total univ w (u V)) := by
  obtain ⟨I,f,d,hist,localLaw⟩ := step
  let _ : Fintype I := f
  let _ : DecidableEq I := d
  let rhs := fun x => a * z x + K * (1 + ∑ V ∈ sub, u V x)
  have cell (j : I) :
      total (univ.filter (fun x => hist x = j)) w z' ≤
        total (univ.filter (fun x => hist x = j)) w rhs := by
    rcases localLaw j with h|uTest
    · apply sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left ((h x hx).trans
        (le_add_of_nonneg_left (mul_nonneg pa (pz x)))) (pw x)
    · obtain ⟨t⟩ := uTest
      apply (localized pw t).trans
      rw [total,mul_sum]
      apply sum_le_sum
      intro x _
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (pw x)
      exact le_add_of_nonneg_right (mul_nonneg pk (add_nonneg zero_le_one
        (sum_nonneg (fun V _ => pu V x))))
  have across := sum_le_sum (s := univ) (fun i _ => cell i)
  unfold total at *
  rw [sum_fiberwise _ hist, sum_fiberwise _ hist] at across
  apply across.trans
  simp only [rhs, mul_add, mul_left_comm (w _) a, mul_left_comm (w _) K,
    mul_one, sum_add_distrib, ← mul_sum]
  rw [← sum_mul]
  refine add_le_add le_rfl (add_le_add (mul_le_of_le_one_left pk mass)
    (mul_le_mul_of_nonneg_left ?_ pk))
  rw [sum_comm (s := sub)]
  simp only [mul_sum,le_refl]

end MRChecks.Exposure
#print axioms MRChecks.Exposure.conditional
