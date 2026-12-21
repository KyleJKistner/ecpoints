import Bridge.PowerLocalLabels

/-!
# Tame labels generating a prescribed cyclic subgroup

A nontrivial cyclic subgroup contributes one label for each generator
exactly when its order divides q − 1 and q is outside the exclusion set.
A further test on q can specify a width or an interval.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4800
namespace ECPoints.PowerLocal.CyclicLabels
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame
open Conditioning
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {C D : Subgroup G}

theorem card (S : PrimeSet) (q : Nat.Primes) (hC : C ∈ cyclicSubgroups G) :
    ((labels G S q).filter fun g => Subgroup.zpowers g = C).card =
      if q ∉ S ∧ Nat.card C ∣ q.val - 1 then Nat.totient (Nat.card C) else 0 := by
  by_cases hs : q ∈ S
  · simp [labels, hs]
  rw [labels, ite_eq_right hs]
  by_cases hd : Nat.card C ∣ q.val - 1
  · rw [ite_eq_left (And.intro hs hd), ← card_zpowers_eq_totient G hC]
    apply congrArg Finset.card
    ext g
    simp only [tameInertiaElems, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hg, he⟩
      rw [← he, Nat.card_zpowers] at hd
      exact ⟨⟨hg, hd⟩, he⟩
  · rw [ite_eq_right (fun h => hd h.2), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g hg he
    rw [← he, Nat.card_zpowers] at hd
    exact hd (Finset.mem_filter.mp hg).2.2

theorem card_test (S : PrimeSet) (q : Nat.Primes) (hC : C ∈ cyclicSubgroups G)
    (test : Nat.Primes → Prop) [Decidable (test q)] :
    ((labels G S q).filter fun g => test q ∧ Subgroup.zpowers g = C).card =
      if test q ∧ q ∉ S ∧ Nat.card C ∣ q.val - 1 then Nat.totient (Nat.card C) else 0 := by
  by_cases ht : test q
  · simpa only [ht, true_and] using card S q hC
  · simp [ht]

/-- Number of admissible markings as a real weight. -/
def weight (S : PrimeSet) (C : Subgroup G) (test : Nat.Primes → Prop) (q : Nat.Primes) : ℝ :=
  if test q ∧ q ∉ S ∧ Nat.card C ∣ q.val - 1 then (Nat.totient (Nat.card C) : ℝ) else 0

theorem weight_eq_card (S : PrimeSet) (q : Nat.Primes) (hC : C ∈ cyclicSubgroups G)
    (test : Nat.Primes → Prop) :
    weight S C test q =
      (((labels G S q).filter fun g => test q ∧ Subgroup.zpowers g = C).card : ℝ) := by
  rw [card_test S q hC, weight]
  split <;> simp

omit [Fintype G] in
theorem weight_nonneg (S : PrimeSet) (C : Subgroup G) (test : Nat.Primes → Prop)
    (q : Nat.Primes) : 0 ≤ weight S C test q := by
  unfold weight
  split <;> positivity

theorem weight_le_localWeight (S : PrimeSet) (q : Nat.Primes) (hC : C ∈ cyclicSubgroups G)
    (test : Nat.Primes → Prop) : weight S C test q ≤ (localWeight G S q : ℝ) := by
  rw [weight_eq_card S q hC, ← labels_card]
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

theorem proportion (S : PrimeSet) (q : Nat.Primes) (hC : C ∈ cyclicSubgroups G)
    (test : Nat.Primes → Prop) :
    Labels.proportion S q (fun g => test q ∧ Subgroup.zpowers g = C) =
      weight S C test q / localWeight G S q := by
  rw [Labels.proportion_filter, labels_card, weight_eq_card S q hC]
  exact congrArg (fun s : Finset G => (s.card : ℝ) / localWeight G S q)
    (@Finset.filter_congr_decidable G _ _ _ _)

/-- Cancellation remains valid at zero local weight because then there are
no admissible markings. -/
theorem proportion_mul_localWeight (S : PrimeSet) (q : Nat.Primes) (hC : C ∈ cyclicSubgroups G)
    (test : Nat.Primes → Prop) :
    Labels.proportion S q (fun g => test q ∧ Subgroup.zpowers g = C) *
      localWeight G S q = weight S C test q := by
  rw [proportion S q hC, weight_eq_card S q hC, ← labels_card]
  by_cases hz : (labels G S q).card = 0
  · simp [Finset.card_eq_zero.mp hz]
  · exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hz)

theorem test_one_false (q : Nat.Primes) (hC : C ∈ cyclicSubgroups G)
    (test : Nat.Primes → Prop) : ¬(test q ∧ Subgroup.zpowers (1 : G) = C) := by
  intro h
  exact ((mem_cyclicSubgroups G).mp hC).1 (by rw [← h.2]; simp)

theorem prob_test (S : PrimeSet) (X : ℝ) (q : Nat.Primes) (hC : C ∈ cyclicSubgroups G)
    (test : Nat.Primes → Prop) :
    prob (fun x : Sample G S X => test q ∧ Subgroup.zpowers (Split.value x q) = C) =
      weight S C test q / localWeight G S q *
        prob (fun x : Sample G S X => q.val ∣ x.1.val) := by
  rw [Labels.prob_value S X q (fun g => test q ∧ Subgroup.zpowers g = C)
    (test_one_false q hC test), proportion S q hC]

theorem prob_test_pair (S : PrimeSet) (X : ℝ) {q r : Nat.Primes} (hne : q ≠ r)
    (hC : C ∈ cyclicSubgroups G) (hD : D ∈ cyclicSubgroups G)
    (test other : Nat.Primes → Prop) :
    prob (fun x : Sample G S X =>
      (test q ∧ Subgroup.zpowers (Split.value x q) = C) ∧
      (other r ∧ Subgroup.zpowers (Split.value x r) = D)) =
      weight S C test q / localWeight G S q * (weight S D other r / localWeight G S r) *
        prob (fun x : Sample G S X => q.val * r.val ∣ x.1.val) := by
  rw [Labels.prob_values S X hne (fun g => test q ∧ Subgroup.zpowers g = C)
    (fun g => other r ∧ Subgroup.zpowers g = D) (test_one_false q hC test)
    (test_one_false r hD other), proportion S q hC, proportion S r hD]

end ECPoints.PowerLocal.CyclicLabels
