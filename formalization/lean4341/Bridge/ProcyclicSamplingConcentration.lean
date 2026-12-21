import Bridge.ProcyclicSamplingIndicators

/-!
# Moments and concentration of effective positions on retained fibres

The tested primes are good away from p. The retained information may
include a linear width, the labels at p and bad primes, or arbitrary
constraints on the coordinates outside the tested subset.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Record
open scoped Topology Classical


open Record.Kummer Moments
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n a : ℕ) (ha : a ≤ n+1) (T U : Finset Nat.Primes) (hUT : U ⊆ T)
    (hg : ∀ q ∈ U, q ≠ p ∧ Ramification.Good E q)
    (P : Joint E p n a ha T → Prop) (hP : Outside E p n a ha T U P)
    (pos : ∃ g, P g)
    (σ : Equiv.Perm (Reading p a U)) (j : U → ℕ) (hj : ∀ i, j i ≤ a)

local notation "J₀" => Joint E p n a ha T
local notation "read₀" => readPart E p n a ha T U hUT

attribute [local instance] jointFintype
local notation "H₀" => trialHit E p n a ha T U hUT σ j
local notation "r₀" => trialRate p a U j
variable (I : Finset U) (w : U → ℚ)

def average (X : J₀ → ℚ) : ℚ := sumLaw (uniformOn P) X

theorem average_eq (X : J₀ → ℚ) :
    average E p n a ha T P X =
      (∑ g, if P g then X g else 0) / Nat.card {g // P g} :=
  uniform_average P X

include hg hP pos hj

theorem weighted_average :
    average E p n a ha T P (score I (H₀) w) = center I w (r₀) := by
  have h₁ := trial_marginals E p n a ha T U hUT hg P hP pos σ j hj I
  rw [average,first_exact _ _ _ w _ h₁,uniform_total P pos,mul_one]

theorem weighted_variance :
    average E p n a ha T P (fun g => (score I (H₀) w g - center I w (r₀))^2) =
      spread I w (r₀) := by
  have h₁ := trial_marginals E p n a ha T U hUT hg P hP pos σ j hj I
  have h₂ := trial_pairs E p n a ha T U hUT hg P hP pos σ j hj I
  rw [average,variance_exact _ _ _ w _ h₁ h₂,uniform_total P pos,mul_one]

theorem weighted_concentration (t : ℚ) (ht : 0 ≤ t) :
    conditioned E p n a ha T P (fun g => t ≤ |score I (H₀) w g - center I w (r₀)|) * t^2 ≤
      spread I w (r₀) ∧ spread I w (r₀) ≤ (∑ i ∈ I, w i ^ 2) / 4 := by
  have h₁ := trial_marginals E p n a ha T U hUT hg P hP pos σ j hj I
  have h₂ := trial_pairs E p n a ha T U hUT hg P hP pos σ j hj I
  have h := weighted_tail _ _ _ w _ h₁ h₂ t ht
  rw [uniform_total P pos,mul_one,uniform_mass] at h
  exact ⟨h,spread_le I w (r₀)⟩


theorem conditional_hits :
    let N := successes I (H₀)
    let M := ∑ i ∈ I, (r₀) i
    let V := ∑ i ∈ I, (r₀) i * (1 - (r₀) i)
    average E p n a ha T P (fun g => (N g : ℚ)) = M ∧
    average E p n a ha T P (fun g => ((N g : ℚ) - M)^2) = V ∧
    V ≤ I.card / (4 : ℚ) ∧
    ∀ t : ℚ, 0 < t →
      conditioned E p n a ha T P (fun g => t ≤ |(N g : ℚ)-M|) ≤ V/t^2 := by
  refine ⟨?_,?_,?_,fun t ht => ?_⟩
  · have h : score I (H₀) (fun _ => 1) = fun g => (successes I (H₀) g : ℚ) :=
      funext (score_one I (H₀))
    simpa only [h,center,one_mul] using
      weighted_average E p n a ha T U hUT hg P hP pos σ j hj I (fun _ => 1)
  · simpa only [score_one,center,spread,one_pow,one_mul] using
      weighted_variance E p n a ha T U hUT hg P hP pos σ j hj I (fun _ => 1)
  · simpa only [spread,one_pow,one_mul] using spread_one I (r₀)
  · apply (le_div_iff₀ (pow_pos ht 2)).mpr
    simpa only [score_one,center,spread,one_pow,one_mul] using
      (weighted_concentration E p n a ha T U hUT hg P hP pos σ j hj I (fun _ => 1)
        t ht.le).1

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.average_eq
#print axioms ECPoints.Curve.Sampling.weighted_average
#print axioms ECPoints.Curve.Sampling.weighted_variance
#print axioms ECPoints.Curve.Sampling.weighted_concentration
#print axioms ECPoints.Curve.Sampling.conditional_hits
