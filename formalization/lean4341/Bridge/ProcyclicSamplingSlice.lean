import Bridge.ProcyclicSamplingReadings
import Bridge.ProcyclicSamplingGamma

/-!
# Concentration on a prescribed width with the original group weights

The factor multiplying all moments and the tail bound is the exact
unconditional mass of the width. The statements apply without a
positive-mass hypothesis and allow signed weights.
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

structure Bounds {S : Type*} (I : Finset S) (H : S → Ω → Prop) (w r : S → ℚ)
    (γ : ℚ) : Prop where
  mass : total μ = γ
  mean : sumLaw μ (score I H w) = center I w r * γ
  variance : sumLaw μ (fun g => (score I H w g - center I w r)^2) = spread I w r * γ
  tail : ∀ t : ℚ, 0 ≤ t →
    μ.mass (fun g => t ≤ |score I H w g - center I w r|) * t^2 ≤ spread I w r * γ
  count : ∀ t : ℚ, 0 ≤ t →
    μ.mass (fun g => t ≤ |(successes I H g : ℚ) - ∑ i ∈ I, r i|) * t^2 ≤
      (I.card / (4 : ℚ)) * γ

include uniform hj in
theorem readings_bounds (I : Finset U) (w : U → ℚ) (γ : ℚ) (hγ : total μ = γ) :
    Bounds μ I (succeeds p a U f j) w (trialRate p a U j) γ := by
  obtain ⟨h₁,h₂⟩ := readings_tests μ p a U f uniform j hj I
  rw [← hγ]
  exact ⟨rfl,first_exact _ _ _ _ _ h₁,variance_exact _ _ _ _ _ h₁ h₂,
    weighted_tail _ _ _ _ _ h₁ h₂,count_tail _ _ _ _ h₁ h₂⟩

open Record.Kummer
attribute [local instance] jointFintype
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ) (ha : a ≤ n+1)
    (T : Finset Nat.Primes) (d : ℕ)

local notation "J₀" => Joint E p n a ha T
def hasWidth (g : J₀) := Gamma.dim p g.val.1 = d

abbrev atWidth := restrictedLaw (hasWidth p a E n ha T d)

theorem width_total : total (atWidth p a E n ha T d) = Gamma.weight p E n a ha T d :=
  restricted_total _

theorem width_outside : Outside E p n a ha T U (hasWidth p a E n ha T d) := by
  intro g g' h _
  rw [hasWidth,hasWidth,h]

theorem good_width_bounds (hUT : U ⊆ T)
    (hg : ∀ q ∈ U, q ≠ p ∧ Ramification.Good E q)
    (σ : Equiv.Perm (Reading p a U)) (h : ∀ i, j i ≤ a)
    (I : Finset U) (w : U → ℚ) :
    Bounds (atWidth p a E n ha T d) I (trialHit E p n a ha T U hUT σ j)
      w (trialRate p a U j) (Gamma.weight p E n a ha T d) := by
  let y := fun g => σ (readPart E p n a ha T U hUT g)
  refine readings_bounds _ p a U y ?_ j h I w _ (width_total p a E n ha T d)
  apply restricted_factor _ _ _ (pow_pos (pow_pos p.property.pos _) _)
  exact partial_uniform E p n a ha T U hUT hg _ (width_outside p a U E n ha T d) σ


theorem atWidth_event (Q : J₀ → Prop) :
    (atWidth p a E n ha T d).mass Q =
      (Nat.card {g : J₀ // Gamma.dim p g.val.1 = d ∧ Q g} : ℚ) / Nat.card (J₀) :=
  restricted_mass _ _

theorem width_uniform (hp : 3 ≤ p.val)
    (hc : common E p n a T = cut (level p n)) (σ : Equiv.Perm (Reading p a T))
    (Q : Reading p a T → Prop) :
    (atWidth p a E n ha T d).mass (fun g => Q (observe E p n a ha T σ g)) =
      ((Nat.card {v // Q v} : ℚ) / ((p.val ^ a)^T.card : ℕ)) * total (atWidth p a E n ha T d) := by
  refine restricted_factor _ _ _ (pow_pos (pow_pos p.property.pos _) _) ?_ Q
  intro R
  let P := fun u : LinearImage E p n => Gamma.dim p u.val = d
  change Nat.card {g : J₀ // P (linear E p n a ha T g) ∧ R (observe E p n a ha T σ g)} *
    (p.val ^ a)^T.card =
    Nat.card {g : J₀ // P (linear E p n a ha T g)} * Nat.card {v // R v}
  rw [label_event E p n a ha T hp hc σ P R,label_total E p n a ha T hp hc P,mul_right_comm]

theorem full_width_bounds (hp : 3 ≤ p.val)
    (hc : common E p n a T = cut (level p n)) (σ : Equiv.Perm (Reading p a T))
    (r : T → ℕ) (hr : ∀ i, r i ≤ a) (I : Finset T) (w : T → ℚ) :
    Bounds (atWidth p a E n ha T d) I (fun i g => hit E p n a ha T σ r g i)
      w (trialRate p a T r) (Gamma.weight p E n a ha T d) :=
  readings_bounds _ p a T (observe E p n a ha T σ) (width_uniform p a E n ha T d hp hc σ)
    r hr I w _ (width_total p a E n ha T d)

theorem prime_to_p_bounds (hp : 3 ≤ p.val)
    (hd : ¬ p.val ∣ Nat.card (residual E p).asGroupHom.range)
    (σ : Equiv.Perm (Reading p a T)) (r : T → ℕ) (hr : ∀ i, r i ≤ a)
    (I : Finset T) (w : T → ℚ) :
    Bounds (atWidth p a E n ha T d) I (fun i g => hit E p n a ha T σ r g i)
      w (trialRate p a T r) (Gamma.weight p E n a ha T d) :=
  full_width_bounds p a E n ha T d hp (common_of_prime_to_p E p n a ha T hp hd) σ r hr I w

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.readings_bounds
#print axioms ECPoints.Curve.Sampling.width_total
#print axioms ECPoints.Curve.Sampling.atWidth_event
#print axioms ECPoints.Curve.Sampling.good_width_bounds
#print axioms ECPoints.Curve.Sampling.width_uniform
#print axioms ECPoints.Curve.Sampling.full_width_bounds
#print axioms ECPoints.Curve.Sampling.prime_to_p_bounds
