import MRField.Readings

/-!
# Relative Frobenius statistics on weighted prime intervals

No bound on the normal closure of the ambient field is used.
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

open CyclicTests
variable [Fintype G] {R : Finset Nat.Primes} {n : ℕ} [NeZero n] {C t u : ℝ}

def row (q : GK K →* G) (n : ℕ) [NeZero n] (f : G → ℝ) (p : Nat.Primes) : ℝ :=
  if h : Clear K p then
    ∑ v : ↥(ones K p), ∑ x : G, randomize n f (read q h v x)
  else 0

def weighted (q : GK K →* G) (n : ℕ) [NeZero n] (f : G → ℝ)
    (R : Finset Nat.Primes) (t : ℝ) :=
  ∑ p ∈ primesLE t \ R, logp p * row q n f p

theorem unfold_rows (a : Avoid K R) (n : ℕ) [NeZero n] (f : G → ℝ) (t : ℝ) :
    (∑ s : Ticket K G R t, weight t s * randomize n f (draw q a s)) =
      exp (-t) * weighted q n f R t := by
  rw [Fintype.sum_sigma,weighted,mul_sum,← Finset.sum_attach (primesLE t \ R)]
  apply sum_congr Finset.attach_eq_univ.symm
  intro p _
  have hu := a p (mem_sdiff.mp p.prop).2
  rw [row,dite_eq_left hu,Fintype.sum_prod_type]
  simp only [mul_sum,weight,draw,mul_assoc]

def multiplier (G : Type) [Fintype G] (n : ℕ) (M : Type) [Field M] [NumberField M]
    (R : Finset Nat.Primes) (C : ℝ) : ℝ :=
  loss G n * Fintype.card G * (C + primeCost R) * scale M

theorem mult_nonneg (G : Type) [Group G] [Fintype G] (n : ℕ)
    (M : Type) [Field M] [NumberField M] (R : Finset Nat.Primes) (hC : 0 < C) :
    0 ≤ multiplier G n M R C := by
  have := primeCost_nonneg R
  have := scale_pos M
  unfold multiplier loss
  positivity

def Lines : Prop := ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L], OnLine L

theorem weighted_law [IsTotallyComplex K] (hC : 0 < C) (hu : Uniform C) (hz : Lines)
    (hq : IsLocallyConstant q) (sur : Function.Surjective q)
    (hM : Corresponds q ⊥ M) (a : Avoid M R) (ht : 1 ≤ t)
    (hn : ∀ g : G, g^n = 1) (f : G → ℝ) (hf : ∀ g, |f g| ≤ 1) :
    |weighted q n f R t - exp t * ∑ g, f g| ≤
      multiplier G n M R C * exp (7*t/8) := by
  have h := subgroup_law _ _ _ (mul_nonneg (Nat.cast_nonneg _) (cost_nn M R hC t))
    (read_error hC hu hz hq sur hM a ht) hn f hf
  rw [unfold_rows,one_mul] at h
  have e : exp (7*t/8) = exp t * exp (-t/8) := by rw [← exp_add]; congr 1; ring
  rw [e]
  refine le_trans (b := exp t * (loss G n * (Fintype.card G * cost M R C t))) ?_ ?_
  · refine le_trans (b := exp t * |exp (-t) * weighted q n f R t - ∑ g, f g|) ?_
      (mul_le_mul_of_nonneg_left h (exp_pos _).le)
    conv_rhs => lhs; rw [← abs_of_pos (exp_pos t)]
    rw [← abs_mul,mul_sub,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  · unfold multiplier cost
    exact le_of_eq (by ring)

end MRField.Frobenius
#print axioms MRField.Frobenius.weighted_law
