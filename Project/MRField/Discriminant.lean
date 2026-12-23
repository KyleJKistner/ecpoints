import MRField.Intermediate
import MRField.Readings
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# Controlling the discriminant by the logarithmic cost of ramification

Compare the local different to the base field at every deleted prime.
The comparison also covers wild ramification.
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

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
variable [Fintype G] {R : Finset Nat.Primes}

theorem degree_formula (sur : Function.Surjective q) (h : Corresponds q ⊥ M) :
    Module.finrank ℚ M = Fintype.card G * Module.finrank ℚ K := by
  let := incAlg h.1
  have he : GKrel K M = (⊥ : Subgroup G).comap q := by
    ext σ
    exact h.2 σ
  have hi := index_GKrel h.1
  rw [he,Subgroup.index_comap_of_surjective _ sur,Subgroup.index_bot,Nat.card_eq_fintype_card] at hi
  rw [hi,mul_comm,Module.finrank_mul_finrank]

theorem discriminant (sur : Function.Surjective q) (h : Corresponds q ⊥ M)
    (a : Avoid M R) :
    rdLog M ≤ rdLog K + primeCost R + R.card * log (Fintype.card G) := by
  have he := degree_formula sur h
  have hl (p : Nat.Primes) :
      diffLog M p ≤ diffLog K p + (logp p + log (Fintype.card G)) := by
    apply Ram.diffLog_le
    intro e
    rw [← add_assoc]
    exact Ram.extension e h.1 he.le
  rw [rdLog_sum R (fun p hp => clear_iff.mp (a p hp)),
    rdLog_sum R (fun p hp => clear_iff.mp (a.below h.1 p hp))]
  refine (sum_le_sum (fun p (_ : p ∈ R) => hl p)).trans_eq ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,primeCost,add_assoc]

theorem scale_degree (sur : Function.Surjective q) (h : Corresponds q ⊥ M)
    (a : Avoid M R) :
    scale M ≤ 1 + Fintype.card G * (Module.finrank ℚ K : ℝ) *
      (1 + (rdLog K + primeCost R + R.card * log (Fintype.card G))) := by
  rw [scale,OAI.NumberTheory.RankCircuits.Zeta.d,degree_formula sur h,Nat.cast_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (discriminant sur h a)) (by positivity))

end MRField.Frobenius
#print axioms MRField.Frobenius.scale_degree
