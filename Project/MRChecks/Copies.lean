import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ramified supports in several copies of the conductor experiment

I indexes the prime factors of one candidate discriminant away from S.
J indexes copies of the sample. Only their separate marginal estimates
are needed. All bounds are raised to integral powers, avoiding roots.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Copies
open MeasureTheory Finset
open scoped BigOperators

variable {Ω I J : Type} {m : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (seen : J → I → Set Ω) [Fintype I] [Fintype J] [Nonempty J]

def cover (seen : J → I → Set Ω) : Set Ω := {x | ∀ i, ∃ j, x ∈ seen j i}
def piece (seen : J → I → Set Ω) (g : I → J) : Set Ω := {x | ∀ i, x ∈ seen (g i) i}

/-- A marginal upper bound for a specified square-free divisor in one
of the copies, for example w(d)/N(d) times an absolute constant. -/
def Marginal (q : I → ℝ) (C : ℝ) : Prop :=
  ∀ j s, μ.real {x | ∀ i ∈ s, x ∈ seen j i} ≤ C * ∏ i ∈ s, q i

variable {q : I → ℝ} {C : ℝ}

omit [Nonempty J] in
theorem piece_bound (h : Marginal μ seen q C) (g : I → J) :
    (μ.real (piece seen g)) ^ Fintype.card J ≤ C ^ Fintype.card J * ∏ i, q i := by
  classical
  have one (j : J) :
      μ.real (piece seen g) ≤ C * ∏ i ∈ univ.filter (fun i => g i = j), q i := by
    apply (measureReal_mono (μ := μ) _).trans (h j (univ.filter (fun i => g i = j)))
    intro x hx i hi
    rw [← (mem_filter.mp hi).2]
    exact hx i
  have p := prod_le_prod₀ (s := (univ : Finset J)) (fun _ _ => measureReal_nonneg)
    (fun j _ => one j)
  rw [prod_const, card_univ,prod_mul_distrib, prod_const,card_univ, Finset.prod_fiberwise univ g q] at p
  exact p

theorem combined (h : Marginal μ seen q C) :
    (μ.real (cover seen)) ^ Fintype.card J ≤
      C ^ Fintype.card J * ∏ i, ((Fintype.card J : ℝ) ^ Fintype.card J * q i) := by
  classical
  have sub : cover seen ⊆ ⋃ g, piece seen g := by
    intro x hx
    choose g hg using (show ∀ i, ∃ j, x ∈ seen j i from hx)
    exact Set.mem_iUnion.mpr ⟨g,hg⟩
  obtain ⟨g,_,best⟩ := exists_max_image univ (fun g => μ.real (piece seen g))
    univ_nonempty
  have b : μ.real (cover seen) ≤
      (Fintype.card J : ℝ) ^ Fintype.card I * μ.real (piece seen g) := by
    apply (measureReal_mono sub).trans
    apply (measureReal_iUnion_fintype_le (μ := μ) (piece seen)).trans
    apply (sum_le_sum (s := univ) best).trans
    simp
  apply (pow_le_pow_left₀ measureReal_nonneg b (Fintype.card J)).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (piece_bound μ seen h g) (by positivity)).trans
  rw [prod_mul_distrib,prod_const,card_univ,← pow_mul,← pow_mul, Nat.mul_comm]
  exact le_of_eq (by ring)

/-- Squaring absorbs the number of assignments in the prime factors.
For q_i = w(i)/N(i), a nontrivial factor in the product bound is
needed only at the fixed finite set of small primes. -/
theorem weighted (h : Marginal μ seen q C) (N : I → ℝ) (nn : ∀ i, 0 ≤ N i)
    {B : ℝ} (cost : (∏ i, (((Fintype.card J : ℝ) ^ Fintype.card J * q i)^2 * N i)) ≤ B) :
    (μ.real (cover seen)) ^ (Fintype.card J * 2) * (∏ i, N i) ≤
      (C ^ Fintype.card J)^2 * B := by
  rw [pow_mul]
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (combined μ seen h) 2)
      (prod_nonneg (fun i _ => nn i))).trans
  rw [mul_pow,mul_assoc,← prod_pow,← prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left cost (sq_nonneg _)

end MRChecks.Copies
#print axioms MRChecks.Copies.weighted
