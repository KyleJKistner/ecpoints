import MRField.Intermediate

/-!
# The cost of deleting ramified and exceptional primes
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Frobenius
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Prime.PIT Local IntermediateField Finset
open scoped Classical
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {p : Nat.Primes} {G : Type} [Group G]

variable {M : IntermediateField ℚ ℂ} [NumberField M] {q : GK K →* G}
open Real NumberField OAI.NumberTheory.RankCircuits.PNT ZetaPrime

def primeCost (R : Finset Nat.Primes) : ℝ := ∑ p ∈ R, logp p

theorem primeCost_nonneg (R : Finset Nat.Primes) : 0 ≤ primeCost R :=
  sum_nonneg (fun p _ => (logp_pos p).le)

def pruned (L : Type) [Field L] [NumberField L] (R : Finset Nat.Primes) (t : ℝ) :=
  ∑ p ∈ primesLE t \ R, ((ones L p).card : ℝ) * logp p

theorem card_ones (p : Nat.Primes) (L : Type) [Field L] [NumberField L] :
    ((ones L p).card : ℝ) ≤ scale L := by
  rw [← coeff_one]
  exact (coeff_le L (p,1)).trans (scale_bounds L).2.1

theorem pruned_loss (L : Type) [Field L] [NumberField L] (R : Finset Nat.Primes) (t : ℝ) :
    |theta L t - pruned L R t| ≤ scale L * primeCost R := by
  let u (p : Nat.Primes) := ((ones L p).card : ℝ) * logp p
  have h (p : Nat.Primes) : 0 ≤ u p := mul_nonneg (Nat.cast_nonneg _) (logp_pos p).le
  have he : theta L t - pruned L R t = ∑ p ∈ primesLE t ∩ R, u p := by
    apply sub_eq_iff_eq_add'.mpr
    have he := sum_sdiff (show primesLE t ∩ R ⊆ primesLE t from inter_subset_left) (f := u)
    rw [sdiff_inter_self_left] at he
    exact he.symm
  rw [he,abs_of_nonneg (sum_nonneg (fun i _ => h i)),primeCost,mul_sum]
  apply le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => h i))
  exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (card_ones p L) (logp_pos p).le

def cost (M : Type) [Field M] [NumberField M] (R : Finset Nat.Primes) (C t : ℝ) :=
  (C + primeCost R) * scale M * exp (-t/8)

theorem cost_nn (M : Type) [Field M] [NumberField M] (R : Finset Nat.Primes)
    {C : ℝ} (hC : 0 < C) (t : ℝ) : 0 ≤ cost M R C t := by
  have := primeCost_nonneg R
  have := scale_pos M
  unfold cost
  positivity

def Uniform (C : ℝ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L],
      OnLine L → ∀ t : ℝ, 1 ≤ t →
        |exp (-t) * theta L t - 1| ≤ C * scale L * exp (-t/8)

theorem relative_cost [IsTotallyComplex L] {t C : ℝ} (hC : 0 < C) (hu : Uniform C)
    (h : L ≤ M) (R : Finset Nat.Primes) (hL : OnLine L) (ht : 1 ≤ t) :
    |exp (-t) * pruned L R t - 1| ≤ cost M R C t := by
  have hp := primeCost_nonneg R
  have hs := scale_pos M
  apply (abs_sub_le _ (exp (-t) * theta L t) _).trans
  rw [← mul_sub,abs_mul,abs_of_pos (exp_pos _),abs_sub_comm (pruned L R t)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (pruned_loss L R t) (exp_pos _).le)
    (hu L hL t ht)).trans ?_
  have hs' := smaller h
  have hl := scale_pos L
  calc
    _ ≤ exp (-t/8) * (scale M * primeCost R) + C * scale M * exp (-t/8) := by
      gcongr <;> linarith
    _ = _ := by unfold cost; ring

end MRField.Frobenius
#print axioms MRField.Frobenius.relative_cost
