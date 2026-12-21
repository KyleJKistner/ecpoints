import Bridge.HaarFiniteTame
import Bridge.PowerLocalMixture
import Bridge.ConductorDivisibility

/-!
# Arithmetic probabilities on the actual labeled conductor sample

For any property of the conductor the fiber is the product of its local
label types. This gives the scalar weighted sum even at zero or negative
cutoffs. The analytic divisibility estimates therefore hold in the
uniform labeled sample, with the same simultaneous quantifiers.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite.Tame
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open Filter Topology
open scoped Classical

variable (G : Type) [CommGroup G] [Fintype G] (S : PrimeSet)

abbrev LabelFiber (m : ℕ) := ∀ q : ↥m.primeFactors, ↥(labels G S (prime q))

theorem fiber_card {m : ℕ} (hm : Squarefree m) :
    (Nat.card (LabelFiber G S m) : ℝ) = conductorWeight G S m := by
  rw [Nat.card_eq_fintype_card,Fintype.card_pi, Nat.cast_prod]
  simp only [Fintype.card_coe,labels_card,conductorWeight,sqfreeMult,hm,↓reduceIte]
  rfl

theorem conductor_count (P : ℕ → Prop) [DecidablePred P] (X : ℝ) :
    (Nat.card {x : Sample G S X // P x.1.val} : ℝ) =
      ∑ m ∈ (Finset.Icc 1 ⌊X⌋₊).filter P, conductorWeight G S m := by
  have h (m : ↥(conductors X)) :
      (Nat.card {x : LabelFiber G S m.val // P m.val} : ℝ) =
        if P m.val then conductorWeight G S m.val else 0 := by
    by_cases hP : P m.val
    · simp only [hP,↓reduceIte]
      have e : {x : LabelFiber G S m.val // True} ≃ LabelFiber G S m.val :=
        Equiv.subtypeUnivEquiv (fun _ => trivial)
      rw [Nat.card_congr e]
      exact fiber_card G S (Finset.mem_filter.mp m.property).2
    · simp [hP]
  rw [Mixture.card_event (A := fun m : ↥(conductors X) => LabelFiber G S m.val)
    (fun m _ => P m.val),Nat.cast_sum]
  simp_rw [h]
  let a (m : ℕ) : ℝ := if P m then conductorWeight G S m else 0
  change (∑ m : ↥(conductors X), a m.val) = _
  rw [Finset.sum_coe_sort,conductors,Finset.sum_filter,Finset.sum_filter]
  unfold a
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : Squarefree m
  · simp only [hm,↓reduceIte]
  · simp [hm,conductorWeight,sqfreeMult]

theorem prob_dvd (r : ℕ) (X : ℝ) :
    prob (fun x : Sample G S X => r ∣ x.1.val) = divProb G S X r := by
  rw [prob,conductor_count G S (fun m => r ∣ m) X,Nat.card_eq_fintype_card,sample_card]
  rfl

variable [Nontrivial G]

theorem sample_div_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ r : ℕ,
      prob (fun x : Sample G S X => r ∣ x.1.val) ≤
        C * (conductorWeight G S r / (r : ℝ)) := by
  simp_rw [prob_dvd]
  exact divProb_le_const_mul G S

theorem sample_prime_central {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let T := Real.log (Real.log X)
      ∀ q : Nat.Primes, T ≤ (q.val : ℝ) → (q.val : ℝ) ≤ X ^ (1 / T) →
        |prob (fun x : Sample G S X => q.val ∣ x.1.val) - (localWeight G S q : ℝ) / (q.val : ℝ)| ≤
          ε * ((localWeight G S q : ℝ) / (q.val : ℝ)) := by
  simp_rw [prob_dvd]
  exact divProb_prime_central_range G S hε

theorem sample_two_primes_central {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let T := Real.log (Real.log X)
      ∀ q₁ q₂ : Nat.Primes, q₁ ≠ q₂ →
        T ≤ (q₁.val : ℝ) → (q₁.val : ℝ) ≤ X ^ (1 / T) →
        T ≤ (q₂.val : ℝ) → (q₂.val : ℝ) ≤ X ^ (1 / T) →
        |prob (fun x : Sample G S X => q₁.val * q₂.val ∣ x.1.val) -
          ((localWeight G S q₁ : ℝ) * (localWeight G S q₂ : ℝ)) /
            ((q₁.val * q₂.val : ℕ) : ℝ)| ≤
          ε * (((localWeight G S q₁ : ℝ) * (localWeight G S q₂ : ℝ)) /
            ((q₁.val * q₂.val : ℕ) : ℝ)) := by
  simp_rw [prob_dvd]
  exact divProb_two_primes_central_range G S hε

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.prob_dvd
#print axioms ECPoints.Conductor.HaarFinite.Tame.sample_two_primes_central
