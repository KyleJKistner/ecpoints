import Bridge.PowerLocalLabelsFiber
import Bridge.PowerLocalMixture

/-!
# One-prime and two-prime tame label probabilities

Summing over conductors factors out the uniform label proportions from
the divisibility probability. Empty fibers contribute zero to both counts,
and no positivity hypothesis is imposed on the total sample size.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
namespace ECPoints.PowerLocal.Labels
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame
open Conditioning
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {X : ℝ}

private theorem sample_count (P : Sample G S X → Prop) :
    Nat.card (Subtype P) =
      ∑ m : ↥(conductors X), Nat.card {v : Fiber G S m.val // P ⟨m, v⟩} :=
  Mixture.card_event (A := fun m : ↥(conductors X) => Fiber G S m.val)
    (fun m v => P ⟨m, v⟩)

/-- A fixed ratio on all inhabited conductor fibers gives the same ratio on
the whole sample, including the case of an empty sample. -/
theorem transfer (P Q : Sample G S X → Prop) (c : ℝ)
    (h : ∀ m : ↥(conductors X), Nonempty (Fiber G S m.val) →
      prob (fun v : Fiber G S m.val => P ⟨m, v⟩) =
        c * prob (fun v : Fiber G S m.val => Q ⟨m, v⟩)) :
    prob P = c * prob Q := by
  rw [prob, prob, sample_count, sample_count, Nat.cast_sum, Nat.cast_sum, ← mul_div_assoc,
    Finset.mul_sum]
  refine congrArg (fun n : ℝ => n / (Nat.card (Sample G S X) : ℝ)) (Finset.sum_congr rfl ?_)
  intro m _
  cases isEmpty_or_nonempty (Fiber G S m.val) with
  | inl he => simp
  | inr hn =>
    have hm : (Nat.card (Fiber G S m.val) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have he := h m hn
    rw [prob, prob, ← mul_div_assoc, div_left_inj' hm] at he
    exact he

private theorem factor_mem (m : ↥(conductors X)) (q : Nat.Primes) (hd : q.val ∣ m.val) :
    q.val ∈ m.val.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨q.property, hd, (Finset.mem_filter.mp m.property).2.ne_zero⟩

theorem prob_one (S : PrimeSet) (X : ℝ) (q : Nat.Primes) (P : G → Prop) :
    prob (fun x : Sample G S X => q.val ∣ x.1.val ∧ P (Split.value x q)) =
      proportion S q P * prob (fun x : Sample G S X => q.val ∣ x.1.val) := by
  apply transfer
  intro m hn
  by_cases hd : q.val ∣ m.val
  · let i : ↥m.val.primeFactors := ⟨q.val, factor_mem m q hd⟩
    have hv (v : Fiber G S m.val) :
        Split.value (⟨m, v⟩ : Sample G S X) q = (v i).val :=
      Split.value_factor (⟨m, v⟩ : Sample G S X) i
    simp only [hd, true_and, hv, prob_true, mul_one]
    exact marginal i P
  · simp only [hd, false_and, prob_false, mul_zero]

theorem prob_pair (S : PrimeSet) (X : ℝ) {q r : Nat.Primes} (hne : q ≠ r) (P Q : G → Prop) :
    prob (fun x : Sample G S X =>
        q.val * r.val ∣ x.1.val ∧ P (Split.value x q) ∧ Q (Split.value x r)) =
      proportion S q P * proportion S r Q *
        prob (fun x : Sample G S X => q.val * r.val ∣ x.1.val) := by
  apply transfer
  intro m hn
  by_cases hd : q.val * r.val ∣ m.val
  · let i : ↥m.val.primeFactors := ⟨q.val, factor_mem m q ((dvd_mul_right _ _).trans hd)⟩
    let j : ↥m.val.primeFactors := ⟨r.val, factor_mem m r ((dvd_mul_left _ _).trans hd)⟩
    have hij : i ≠ j := fun e => hne (Subtype.ext (congrArg (fun a : ↥m.val.primeFactors => a.val) e))
    have hi (v : Fiber G S m.val) :
        Split.value (⟨m, v⟩ : Sample G S X) q = (v i).val :=
      Split.value_factor (⟨m, v⟩ : Sample G S X) i
    have hj (v : Fiber G S m.val) :
        Split.value (⟨m, v⟩ : Sample G S X) r = (v j).val :=
      Split.value_factor (⟨m, v⟩ : Sample G S X) j
    simp only [hd, true_and, hi, hj, prob_true, mul_one]
    exact pair i j hij P Q
  · simp only [hd, false_and, prob_false, mul_zero]

private theorem dvd_of_label {q : Nat.Primes} {P : G → Prop} (hP : ¬P 1)
    (x : Sample G S X) (h : P (Split.value x q)) : q.val ∣ x.1.val := by
  have hn : Split.value x q ≠ 1 := fun he => hP (he ▸ h)
  exact Nat.dvd_of_mem_primeFactors ((Split.mem_support x q).mp
    ((Split.value_ne_one_iff x q).mp hn))

theorem prob_value (S : PrimeSet) (X : ℝ) (q : Nat.Primes) (P : G → Prop) (hP : ¬P 1) :
    prob (fun x : Sample G S X => P (Split.value x q)) =
      proportion S q P * prob (fun x : Sample G S X => q.val ∣ x.1.val) := by
  rw [← prob_one]
  exact congrArg prob (funext fun x => propext
    ⟨fun hx => ⟨dvd_of_label hP x hx, hx⟩, And.right⟩)

theorem prob_values (S : PrimeSet) (X : ℝ) {q r : Nat.Primes} (hne : q ≠ r)
    (P Q : G → Prop) (hP : ¬P 1) (hQ : ¬Q 1) :
    prob (fun x : Sample G S X => P (Split.value x q) ∧ Q (Split.value x r)) =
      proportion S q P * proportion S r Q *
        prob (fun x : Sample G S X => q.val * r.val ∣ x.1.val) := by
  rw [← prob_pair S X hne P Q]
  have cop := (Nat.coprime_primes q.property r.property).mpr (fun e => hne (Subtype.ext e))
  exact congrArg prob (funext fun x => propext
    ⟨fun hx => ⟨cop.mul_dvd_of_dvd_of_dvd (dvd_of_label hP x hx.1)
      (dvd_of_label hQ x hx.2), hx⟩, And.right⟩)

private theorem one_not_mem {q : Nat.Primes} {A : Finset G} (h : A ⊆ labels G S q) :
    1 ∉ A := by
  intro h1
  have he := h h1
  by_cases hq : q ∈ S
  · simp [labels, hq] at he
  · rw [labels, ite_eq_right hq] at he
    exact (Finset.mem_filter.mp he).2.1 rfl

theorem prob_mem (X : ℝ) {q : Nat.Primes} {A : Finset G} (hA : A ⊆ labels G S q) :
    prob (fun x : Sample G S X => Split.value x q ∈ A) =
      ((A.card : ℝ) / (labels G S q).card) * prob (fun x : Sample G S X => q.val ∣ x.1.val) := by
  rw [prob_value S X q (fun g => g ∈ A) (one_not_mem hA), proportion_subset hA]

theorem prob_mem_pair (X : ℝ) {q r : Nat.Primes} (hne : q ≠ r) {A B : Finset G}
    (hA : A ⊆ labels G S q) (hB : B ⊆ labels G S r) :
    prob (fun x : Sample G S X => Split.value x q ∈ A ∧ Split.value x r ∈ B) =
      ((A.card : ℝ) / (labels G S q).card) * ((B.card : ℝ) / (labels G S r).card) *
        prob (fun x : Sample G S X => q.val * r.val ∣ x.1.val) := by
  rw [prob_values S X hne (fun g => g ∈ A) (fun g => g ∈ B) (one_not_mem hA) (one_not_mem hB),
    proportion_subset hA, proportion_subset hB]

end ECPoints.PowerLocal.Labels
