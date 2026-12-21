import Bridge.ProcyclicSamplingRestricted
import Bridge.ProcyclicSamplingConcentration

/-!
# Uniform labels imply the correct one-prime and distinct-pair masses

An arbitrary subprobability law is allowed, including the zero law.
This will include the weights of widths of mass zero.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Record
open scoped Topology Classical


open Selmer.Trials Moments
variable {Ω : Type*} [Fintype Ω] (μ : Law Ω)
    (p : Nat.Primes) (a : ℕ) (U : Finset Nat.Primes)
    (f : Ω → Reading p a U)
    (uniform : ∀ Q : Reading p a U → Prop, μ.mass (fun g => Q (f g)) =
      ((Nat.card {v // Q v} : ℚ) / ((p.val ^ a) ^ U.card : ℕ)) * total μ)
    (j : U → ℕ) (hj : ∀ i, j i ≤ a)

def succeeds (i : U) (g : Ω) := Effective p a (j i) (f g i)

include uniform hj

theorem reading_profile (flag : U → Option Bool) :
    μ.mass (fun g => Profile p a U j flag (f g)) =
      (∏ i, chance p a (j i) (flag i)) * total μ := by
  have he := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => chance_eq p a (j i) (hj i) (flag i))
  rw [uniform (Profile p a U j flag),profile_card p a U j hj flag,he,
    Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe]
  push_cast
  rfl

theorem readings_selected (I : Finset U) :
    μ.mass (fun g => ∀ i ∈ I, succeeds p a U f j i g) =
      (∏ i ∈ I, trialRate p a U j i) * total μ := by
  let r : U → Option Bool := fun i => if i ∈ I then some true else none
  have he : (fun g => ∀ i ∈ I, succeeds p a U f j i g) =
      (fun g => Profile p a U j r (f g)) := by
    funext g
    apply propext
    apply forall_congr'
    intro i
    by_cases h : i ∈ I <;> simp [r,h,Request,succeeds]
  rw [he,reading_profile μ p a U f uniform j hj r]
  apply congrArg (· * total μ)
  refine (Finset.prod_subset (Finset.subset_univ I) (f := fun i => chance p a (j i) (r i))
    (fun i _ hi' => by simp [r,hi',chance])).symm.trans ?_
  exact Finset.prod_congr rfl fun i h => by simp [r,h,chance,portion,trialRate]

theorem readings_tests (I : Finset U) :
    Marginals μ I (succeeds p a U f j) (trialRate p a U j) ∧
    Moments.Pairwise μ I (succeeds p a U f j) (trialRate p a U j) := by
  constructor
  · intro i _
    simpa using readings_selected μ p a U f uniform j hj {i}
  · intro i _ l _ ne
    simpa [ne] using readings_selected μ p a U f uniform j hj {i,l}

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.reading_profile
#print axioms ECPoints.Curve.Sampling.readings_selected
#print axioms ECPoints.Curve.Sampling.readings_tests
