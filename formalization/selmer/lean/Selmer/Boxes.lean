import Selmer.Exposure
import Selmer.Support

/-!
# Retained product boxes and the two-conductor support estimate

The index `d` specifies the outside data. The positions, admissible marks
and label spaces can all depend on that index. We put the original sample
and the two conditional copies on concrete finite spaces. The input divisor
estimate is required only for the mixture of original boxes. In particular
there is no assertion of a uniform divisor estimate after fixing a box,
a label, a baseline, or the result of a search.
-/

set_option autoImplicit false
noncomputable section

namespace Selmer.Boxes
open scoped Classical
open Exposure
open Support (Admissible rad Marginal Copies)

section Coupling

variable {D : Type*} {I : D → Type*} {X L : (d : D) → I d → Type*}
  (ρ : D → ℚ) (v : ∀ d i, X d i → L d i)

/-- A draw in the original retained family. -/
abbrev Draw (X : (d : D) → I d → Type*) := Σ d, ∀ i, X d i

/-- An outside box, one tuple of labels and two conditional copies. -/
abbrev Pair := Σ d, Outcome (v d)

/-- Include a fair bit at each position, sampled independently. -/
abbrev Flips := Σ d, Outcome (v d) × (I d → Bool)

def choose (s : ∀ d, (∀ i, L d i) → I d → Bool) (z : Pair v) : Draw X :=
  ⟨z.1, forget (v z.1) z.2.1 (pick (s z.1 z.2.1) z.2.2.1 z.2.2.2)⟩

def left (z : Pair v) : Draw X := ⟨z.1, forget (v z.1) z.2.1 z.2.2.1⟩

def right (z : Pair v) : Draw X := ⟨z.1, forget (v z.1) z.2.1 z.2.2.2⟩

def flipped (z : Flips v) : Draw X :=
  ⟨z.1, forget (v z.1) z.2.1.1 (pick z.2.2 z.2.1.2.1 z.2.1.2.2)⟩

variable [∀ d, Fintype (I d)] [∀ d, DecidableEq (I d)] [∀ d i, Fintype (X d i)]
  [∀ d i, DecidableEq (L d i)]

/-- The outside weights `ρ` are left unchanged. -/
def original (X : (d : D) → I d → Type*) [∀ d i, Fintype (X d i)] (x : Draw X) : ℚ :=
  ρ x.1 / Fintype.card (∀ i, X x.1 i)

def paired (z : Pair v) : ℚ := ρ z.1 * weight (v z.1) z.2

def fair (z : Flips v) : ℚ :=
  (ρ z.1 * weight (v z.1) z.2.1) / Fintype.card (I z.1 → Bool)

theorem paired_nonneg (hρ : ∀ d, 0 ≤ ρ d) (z : Pair v) : 0 ≤ paired ρ v z :=
  mul_nonneg (hρ _) (weight_nonneg (v _) z.2)

theorem fair_nonneg (hρ : ∀ d, 0 ≤ ρ d) (z : Flips v) : 0 ≤ fair ρ v z :=
  div_nonneg (paired_nonneg ρ v hρ ⟨z.1,z.2.1⟩) (Nat.cast_nonneg _)

variable [Fintype D]

theorem original_mean (f : Draw X → ℚ) :
    (∑ x, original ρ X x * f x) = ∑ d, ρ d * uniform (fun y => f ⟨d,y⟩) := by
  rw [Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro d
  dsimp only [original, uniform]
  rw [← Finset.mul_sum, div_mul_eq_mul_div, mul_div_assoc]

variable [∀ d i, Fintype (L d i)]

/-- The choice of positions may depend on the entire label tuple. -/
theorem chosen_mean (s : ∀ d, (∀ i, L d i) → I d → Bool) (f : Draw X → ℚ) :
    (∑ z, paired ρ v z * f (choose v s z)) = ∑ x, original ρ X x * f x := by
  rw [original_mean, Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro d
  dsimp only [paired, choose]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [weighted]
  exact congrArg (ρ d * ·) (switched (v d) (s d) (fun y => f ⟨d,y⟩))

/-- The same identity for the fair switches, with the pair drawn before
the bits. Neither side conditions on success of the search. -/
theorem flipped_mean (f : Draw X → ℚ) :
    (∑ z, fair ρ v z * f (flipped v z)) = ∑ x, original ρ X x * f x := by
  rw [original_mean, Fintype.sum_sigma]
  refine Eq.trans ?_ (retained ρ v (fun d y => f ⟨d,y⟩))
  apply Fintype.sum_congr
  intro d
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Fintype.sum_congr
  intro z
  dsimp only [fair, flipped, uniform]
  rw [← Finset.mul_sum, div_mul_eq_mul_div, mul_assoc, mul_div_assoc, mul_div_assoc]

/-- Total mass, including a possible loss before the boxes were retained. -/
theorem retained_mass :
    (∑ z, paired ρ v z) = (∑ x, original ρ X x) ∧
    (∑ z, fair ρ v z) = (∑ x, original ρ X x) := by
  simpa only [mul_one] using And.intro (chosen_mean ρ v (fun _ _ _ => false) (fun _ => 1))
    (flipped_mean ρ v (fun _ => 1))

variable {good : ℕ → Prop} {C : ℚ} {W : ℕ} {m : Draw X → ℕ}

private theorem event_of_mean {A B : Type*} [Fintype A] [Fintype B]
    {μ : A → ℚ} {ν : B → ℚ} {π : B → A}
    (h : ∀ f : A → ℚ, ∑ z, ν z * f (π z) = ∑ x, μ x * f x) (E : A → Prop) :
    Support.mass ν (fun z => E (π z)) = Support.mass μ E := by
  simpa only [Support.mass, mul_ite, mul_one, mul_zero] using h (fun x => if E x then 1 else 0)

/-- Start with the multiplicative local weight bound on the mixture itself.
The expression on the left is a retained sum over the outside data. -/
theorem marginal_of_mixture (w : ℕ → ℕ) (hC : 0 ≤ C)
    (hw : ∀ p, Prime p → good p → w p ≤ W)
    (h : ∀ s, Admissible good s →
      (∑ d, ρ d * uniform (fun y => if rad s ∣ m ⟨d,y⟩ then 1 else 0)) ≤
        C * (∏ p ∈ s, w p : ℕ) / rad s) :
    Marginal good C W (original ρ X) m := by
  apply Support.marginal_of_local_weights w hC hw
  intro s hs
  refine le_trans (le_of_eq ?_) (h s hs)
  rw [← original_mean ρ (fun x => if rad s ∣ m x then 1 else 0), Support.mass]
  apply Fintype.sum_congr
  intro x
  by_cases hd : rad s ∣ m x <;> simp [hd]

theorem chosen_marginal (s : ∀ d, (∀ i, L d i) → I d → Bool)
    (h : Marginal good C W (original ρ X) m) :
    Marginal good C W (paired ρ v) (fun z => m (choose v s z)) := by
  intro t ht
  rw [event_of_mean (chosen_mean ρ v s) (fun x => rad t ∣ m x)]
  exact h t ht

theorem fair_marginal (h : Marginal good C W (original ρ X) m) :
    Marginal good C W (fair ρ v) (fun z => m (flipped v z)) := by
  intro t ht
  rw [event_of_mean (flipped_mean ρ v) (fun x => rad t ∣ m x)]
  exact h t ht

/-- Instantiation of the support estimates on the actual pair of draws.
The evidence for both marginals comes from one estimate on the original
boxes, prior to any further conditioning. -/
def completed (hρ : ∀ d, 0 ≤ ρ d) (h : Marginal good C W (original ρ X) m) :
    Copies (Pair v) good C W where
  weight := paired ρ v
  nonneg := paired_nonneg ρ v hρ
  left z := m (left v z)
  right z := m (right v z)
  left_bound := chosen_marginal ρ v (fun _ _ _ => false) h
  right_bound := chosen_marginal ρ v (fun _ _ _ => true) h

/-- The inverse cube-root estimate for a support dividing the product. -/
theorem two_conductors (hρ : ∀ d, 0 ≤ ρ d) (h : Marginal good C W (original ρ X) m)
    {s : Finset ℕ} (hs : Admissible good s) (hW : 0 < W) (hC : 0 ≤ C)
    {t : ℚ} (ht : 0 ≤ t) (hc : t ^ 3 ≤ rad s) :
    Support.mass (paired ρ v) (fun z => rad s ∣ m (left v z) * m (right v z)) * t ≤
      Support.budget C W :=
  (completed ρ v hρ h).two_copy hs hW hC ht hc

end Coupling

section Exposures

variable {D : Type*} {I : D → Type*} {X L : (d : D) → I d → Type*}
  (ρ : D → ℚ) (v : ∀ d i, X d i → L d i)
  (outside : D → Finset ℕ) (q : ∀ d i, X d i → ℕ)

/-- Outside primes together with the primes underlying the revealed marks,
ignoring multiplicities. -/
def primes (x : Draw X) (S : Finset (I x.1)) : Finset ℕ :=
  outside x.1 ∪ S.image (fun i => q x.1 i (x.2 i))

variable [∀ d, Fintype (I d)]

def conductor (x : Draw X) : ℕ := rad (primes outside q x Finset.univ)

/-- At a stage of the second exposure the full baseline and the marks at
`S` in the second copy are known. Take each prime only once, even if the
two copies coincide at a position. -/
def seen (z : Pair v) (S : Finset (I z.1)) : ℕ :=
  rad (primes outside q (left v z) Finset.univ ∪ primes outside q (right v z) S)

theorem partial_dvd (x : Draw X) (S : Finset (I x.1)) :
    rad (primes outside q x S) ∣ conductor outside q x :=
  Finset.prod_dvd_prod_of_subset _ _ (fun p => p)
    (Finset.union_subset_union (Finset.Subset.refl _)
      (Finset.image_mono _ (Finset.subset_univ S)))

theorem seen_dvd (z : Pair v) (S : Finset (I z.1)) :
    seen v outside q z S ∣ conductor outside q (left v z) * conductor outside q (right v z) := by
  let A := primes outside q (left v z) Finset.univ
  let B := primes outside q (right v z) S
  have both : rad (A ∪ B) ∣ rad A * rad B :=
    ⟨rad (A ∩ B), Finset.prod_union_inter.symm⟩
  exact dvd_trans both (Nat.mul_dvd_mul_left _ (partial_dvd outside q (right v z) S))

variable [Fintype D] [∀ d, DecidableEq (I d)] [∀ d i, Fintype (X d i)]
  [∀ d i, DecidableEq (L d i)] [∀ d i, Fintype (L d i)]
  {good : ℕ → Prop} {C : ℚ} {W : ℕ} {U J : Type*}

/-- Apply the exceptional-field bound to the actual sets of exposed
primes, simultaneously over every stage. Only one original-family
divisor bound is assumed. The estimate also holds for adaptive choices
of positions, since the divisibility used in the proof is pointwise. -/
theorem exceptional (hρ : ∀ d, 0 ≤ ρ d)
    (h : Marginal good C W (original ρ X) (conductor outside q))
    (F : Support.BadFields U good) (hC : 0 ≤ C) (hW : 0 < W)
    {T : ℕ} (hT : Support.edge F.D F.start ≤ T)
    (S : J → (z : Pair v) → Finset (I z.1)) :
    Support.mass (paired ρ v) (F.exceptional (fun j z => seen v outside q z (S j z)) T)
      ^ (4 * F.D) * T ≤ (32 * F.K * (Support.budget C W * F.B)) ^ (4 * F.D) :=
  F.exceptional_power (completed ρ v hρ h) hC hW hT
    (P := fun j z => seen v outside q z (S j z)) (fun j z => seen_dvd v outside q z (S j z))

/-- With a single copy, only the outside and already sampled marks enter
the current support. The same bound follows by the diagonal coupling. -/
theorem exceptional_single (hρ : ∀ d, 0 ≤ ρ d)
    (h : Marginal good C W (original ρ X) (conductor outside q))
    (F : Support.BadFields U good) (hC : 0 ≤ C) (hW : 0 < W)
    {T : ℕ} (hT : Support.edge F.D F.start ≤ T)
    (S : J → (x : Draw X) → Finset (I x.1)) :
    Support.mass (original ρ X) (F.exceptional (fun j x => rad (primes outside q x (S j x))) T)
      ^ (4 * F.D) * T ≤ (32 * F.K * (Support.budget C W * F.B)) ^ (4 * F.D) := by
  have nn (x : Draw X) : 0 ≤ original ρ X x := div_nonneg (hρ _) (Nat.cast_nonneg _)
  exact F.exceptional_power (Support.diagonal nn h) hC hW hT
    (P := fun j x => rad (primes outside q x (S j x)))
    (fun j x => dvd_mul_of_dvd_left (partial_dvd outside q x (S j x)) _)

end Exposures

end Selmer.Boxes

#print axioms Selmer.Boxes.retained_mass
#print axioms Selmer.Boxes.chosen_marginal
#print axioms Selmer.Boxes.fair_marginal
#print axioms Selmer.Boxes.completed
#print axioms Selmer.Boxes.two_conductors
#print axioms Selmer.Boxes.seen_dvd
#print axioms Selmer.Boxes.exceptional
#print axioms Selmer.Boxes.marginal_of_mixture
#print axioms Selmer.Boxes.exceptional_single
