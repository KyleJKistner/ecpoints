import Bridge.HaarFiniteDivProbability
import Bridge.PowerLocalLabels

/-!
# Uniform central-range probabilities for prescribed sets of labels

In the central range each permitted label at q carries mass (1+o(1))/q.
The same relative error applies simultaneously to arbitrary subsets,
including empty ones, and products at any two distinct primes.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6600

namespace ECPoints.Conductor.HaarFinite.Tame
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open Filter Topology
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet}

def Central (X : ℝ) (q : Nat.Primes) : Prop :=
  let T := Real.log (Real.log X)
  T ≤ (q.val : ℝ) ∧ (q.val : ℝ) ≤ X ^ (1 / T)

def labelMass (q : Nat.Primes) (A : Finset G) : ℝ := A.card / (q.val : ℝ)

omit [CommGroup G] [Fintype G] in
theorem mass_nonneg (q : Nat.Primes) (A : Finset G) : 0 ≤ labelMass q A :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem weight_scale {q : Nat.Primes} {A : Finset G}
    (hA : A ⊆ labels G S q) :
    ((A.card : ℝ) / (labels G S q).card) * ((localWeight G S q : ℝ) / q.val) =
      labelMass q A := by
  rw [← labels_card,← mul_div_assoc,labelMass]
  by_cases h : (labels G S q).card = 0
  · have ha := Nat.eq_zero_of_le_zero (h ▸ Finset.card_le_card hA)
    simp [ha]
  · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h)]

theorem rel_scale {a b c ε : ℝ} (hc : 0 ≤ c) (h : |a-b| ≤ ε * b) :
    |c*a - c*b| ≤ ε * (c*b) := by
  rw [← mul_sub,abs_mul,abs_of_nonneg hc,mul_left_comm ε c]
  exact mul_le_mul_of_nonneg_left h hc

variable (G S) [Nontrivial G]

theorem label_central {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ q : Nat.Primes, Central X q → ∀ A ⊆ labels G S q,
      |prob (fun x : Sample G S X => Split.value x q ∈ A) - labelMass q A| ≤
        ε * labelMass q A := by
  filter_upwards [sample_prime_central G S hε] with X hX
  intro q hq A ha
  rw [Labels.prob_mem X ha,← weight_scale ha]
  exact rel_scale (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (hX q hq.1 hq.2)

theorem label_pair_central {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ q r : Nat.Primes, q ≠ r → Central X q → Central X r →
      ∀ A ⊆ labels G S q, ∀ B ⊆ labels G S r,
        |prob (fun x : Sample G S X => Split.value x q ∈ A ∧ Split.value x r ∈ B) -
          labelMass q A * labelMass r B| ≤ ε * (labelMass q A * labelMass r B) := by
  filter_upwards [sample_two_primes_central G S hε] with X hX
  intro q r hne hq hr A ha B hb
  have he : labelMass q A * labelMass r B =
      ((A.card : ℝ) / (labels G S q).card) * ((B.card : ℝ) / (labels G S r).card) *
      (((localWeight G S q : ℝ) * (localWeight G S r : ℝ)) /
            ((q.val * r.val : ℕ) : ℝ)) := by
    rw [← weight_scale ha,← weight_scale hb,Nat.cast_mul,mul_mul_mul_comm,
      div_mul_div_comm (localWeight G S q : ℝ)]
  rw [Labels.prob_mem_pair X hne ha hb,he]
  exact rel_scale (by positivity) (hX q r hne hq.1 hq.2 hr.1 hr.2)

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.label_central
#print axioms ECPoints.Conductor.HaarFinite.Tame.label_pair_central
