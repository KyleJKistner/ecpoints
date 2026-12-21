import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Prime.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

/-!
# Exceptional ramification supports on the original sample space

Represent a square-free support by a finite set of primes. The two completed
conductors live on one finite weighted space, with arbitrary dependence.
Bounds for each marginal imply a uniform inverse cube-root estimate. We sum
over discriminant ranges and cover all exposure times at once. Neither the
number of exposures nor the number of nonempty ranges enters the result.

The arithmetic inputs are the marginal divisor estimates, the discriminant
bound and a cumulative count of bad fields. The proof uses only rational
inequalities, including for the final uniform epsilon estimate.
-/
set_option autoImplicit false
noncomputable section

namespace Selmer.Support
open Finset
open scoped Classical

/-- Product of the rational primes under the ramification away from the
fixed excluded places. -/
def rad (s : Finset ℕ) : ℕ := ∏ q ∈ s, q

def Admissible (good : ℕ → Prop) (s : Finset ℕ) : Prop :=
  ∀ q ∈ s, Prime q ∧ good q

variable {good : ℕ → Prop} {s t : Finset ℕ}

lemma Admissible.subset (hs : Admissible good s) (ht : t ⊆ s) : Admissible good t :=
  fun q hq => hs q (ht hq)

lemma Admissible.pos (hs : Admissible good s) : 0 < rad s :=
  Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun q hq => (hs q hq).1.ne_zero)

/-- Peel off a prime on the side it divides. The two products in the
result multiply to the full support, even when the samples share primes. -/
theorem split_support {x y : ℕ} (hs : Admissible good s) (h : rad s ∣ x * y) :
    ∃ t ∈ s.powerset, rad t ∣ x ∧ rad (s \ t) ∣ y := by
  induction s using Finset.induction_on generalizing x y with
  | empty => exact ⟨∅, by simp, by simp [rad], by simp [rad]⟩
  | @insert q s hq ih =>
    have hp := (hs q (mem_insert_self _ _)).1
    have hn := Nat.pos_of_ne_zero hp.ne_zero
    have hs' := hs.subset (subset_insert q s)
    have eq : rad (insert q s) = q * rad s := prod_insert hq
    rw [eq] at h
    rcases hp.dvd_or_dvd (dvd_trans (dvd_mul_right _ _) h) with ⟨a,rfl⟩ | ⟨b,rfl⟩
    · rw [mul_assoc] at h
      obtain ⟨t,ht,ha,hy⟩ := ih hs' (Nat.dvd_of_mul_dvd_mul_left hn h)
      have sub := mem_powerset.mp ht
      have qt : q ∉ t := fun hqt => hq (sub hqt)
      refine ⟨insert q t, mem_powerset.mpr (insert_subset_insert q sub), ?_, ?_⟩
      · rw [show rad (insert q t) = q * rad t from prod_insert qt]
        exact Nat.mul_dvd_mul_left _ ha
      · rw [insert_sdiff_insert, sdiff_insert_of_not_mem hq]
        exact hy
    · rw [mul_left_comm] at h
      obtain ⟨t,ht,hx,hb⟩ := ih hs' (Nat.dvd_of_mul_dvd_mul_left hn h)
      have sub := mem_powerset.mp ht
      have qt : q ∉ t := fun hqt => hq (sub hqt)
      have qd : q ∉ s \ t := fun hd => hq (sdiff_subset hd)
      refine ⟨t, mem_powerset.mpr (sub.trans (subset_insert _ _)), hx, ?_⟩
      rw [insert_sdiff_of_not_mem _ qt,
          show rad (insert q (s \ t)) = q * rad (s \ t) from prod_insert qd]
      exact Nat.mul_dvd_mul_left _ hb

/-- Each distinct prime at least A pays for its own factor of A.
At most A smaller primes can occur, uniformly in the support. -/
theorem absorb_small_primes (hs : Admissible good s) {A : ℕ} (hA : 0 < A) :
    A ^ s.card ≤ A ^ A * rad s := by
  let t := s.filter (· < A)
  have sub : t ⊆ s := filter_subset _ _
  have hcard : t.card ≤ A := by
    rw [← card_range A]
    exact card_le_card (fun _ hp => mem_range.mpr (mem_filter.mp hp).2)
  have hbig : A ^ (s \ t).card ≤ rad s := by
    rw [← prod_const]
    apply le_trans (b := rad (s \ t))
    · apply prod_le_prod'
      intro q hq
      obtain ⟨hq',hn⟩ := mem_sdiff.mp hq
      exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨hq',h⟩)
    · exact Nat.le_of_dvd hs.pos (prod_dvd_prod_of_subset _ _ (fun q => q) sdiff_subset)
  rw [← card_sdiff_add_card_eq_card sub, pow_add, mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hA hcard) hbig

variable {Ω ι : Type*} [Fintype Ω] {μ : Ω → ℚ}

/-- Unnormalized mass allows discarded samples to have weight zero. -/
def mass (μ : Ω → ℚ) (E : Ω → Prop) : ℚ := ∑ x, if E x then μ x else 0

lemma mass_nonneg (hμ : ∀ x, 0 ≤ μ x) (E : Ω → Prop) : 0 ≤ mass μ E := by
  apply sum_nonneg
  intro x _
  split
  · exact hμ x
  · exact le_rfl

lemma mass_mono (hμ : ∀ x, 0 ≤ μ x) {E F : Ω → Prop}
    (h : ∀ x, E x → F x) : mass μ E ≤ mass μ F := by
  apply sum_le_sum
  intro x _
  by_cases he : E x
  · simp [he, h x he]
  · simp only [if_neg he]
    split
    · exact hμ x
    · exact le_rfl

lemma mass_cover (hμ : ∀ x, 0 ≤ μ x) {E : Ω → Prop} (t : Finset ι)
    (F : ι → Ω → Prop) (h : ∀ x, E x → ∃ i ∈ t, F i x) :
    mass μ E ≤ ∑ i ∈ t, mass μ (F i) := by
  unfold mass
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  have nn : ∀ i ∈ t, 0 ≤ if F i x then μ x else 0 := by
    intro i _
    split
    · exact hμ x
    · exact le_rfl
  split
  · rename_i hx
    obtain ⟨i,hi,hit⟩ := h x hx
    simpa only [if_pos hit] using single_le_sum nn hi
  · exact sum_nonneg nn

/-- W bounds the local number of markings at each allowed prime. -/
def Marginal (good : ℕ → Prop) (C : ℚ) (W : ℕ) (μ : Ω → ℚ) (m : Ω → ℕ) : Prop :=
  ∀ s, Admissible good s → mass μ (fun x => rad s ∣ m x) * rad s ≤ C * (W : ℚ) ^ s.card

/-- The same outcome x indexes both conductors. -/
structure Copies (Ω : Type*) [Fintype Ω] (good : ℕ → Prop) (C : ℚ) (W : ℕ) where
  weight : Ω → ℚ
  nonneg : ∀ x, 0 ≤ weight x
  left : Ω → ℕ
  right : Ω → ℕ
  left_bound : Marginal good C W weight left
  right_bound : Marginal good C W weight right

variable {C : ℚ} {W : ℕ}

/-- A single conductor can be coupled to itself. -/
def diagonal {m : Ω → ℕ} (hμ : ∀ x, 0 ≤ μ x) (hm : Marginal good C W μ m) :
    Copies Ω good C W := ⟨μ,hμ,m,m,hm,hm⟩

namespace Copies
variable (L : Copies Ω good C W)

def hit (s : Finset ℕ) (x : Ω) := rad s ∣ L.left x * L.right x

def joint (s t : Finset ℕ) (x : Ω) :=
  rad t ∣ L.left x ∧ rad (s \ t) ∣ L.right x

/-- Multiply the two bounds for the same intersection mass. -/
theorem joint_square (hs : Admissible good s) (ht : t ⊆ s) :
    mass L.weight (L.joint s t) ^ 2 * rad s ≤ C ^ 2 * (W : ℚ) ^ s.card := by
  let a := mass L.weight (L.joint s t)
  have ha : 0 ≤ a := mass_nonneg L.nonneg _
  have hu : a * rad t ≤ C * (W : ℚ) ^ t.card :=
    (mul_le_mul_of_nonneg_right (mass_mono L.nonneg
      (E := L.joint s t) (F := fun x => rad t ∣ L.left x) (fun _ h => h.1))
      (Nat.cast_nonneg _)).trans (L.left_bound _ (hs.subset ht))
  have hv : a * rad (s \ t) ≤ C * (W : ℚ) ^ (s \ t).card :=
    (mul_le_mul_of_nonneg_right (mass_mono L.nonneg
      (E := L.joint s t) (F := fun x => rad (s \ t) ∣ L.right x) (fun _ h => h.2))
      (Nat.cast_nonneg _)).trans (L.right_bound _ (hs.subset sdiff_subset))
  have hr : rad (s \ t) * rad t = rad s := prod_sdiff ht
  calc
    _ = (a * rad (s \ t)) * (a * rad t) := by
      rw [← hr, Nat.cast_mul, sq, mul_mul_mul_comm]
    _ ≤ (C * (W : ℚ) ^ (s \ t).card) * (C * (W : ℚ) ^ t.card) :=
      mul_le_mul hv hu (by positivity) (le_trans (by positivity) hv)
    _ = _ := by rw [mul_mul_mul_comm, ← pow_add, card_sdiff_add_card_eq_card ht, sq]

/-- The factor 4 per prime comes from squaring the number of splits. -/
theorem two_copy_square (hs : Admissible good s) :
    mass L.weight (L.hit s) ^ 2 * rad s ≤ C ^ 2 * (4 * (W : ℚ)) ^ s.card := by
  obtain ⟨t,ht,hm⟩ := exists_max_image s.powerset (fun u => mass L.weight (L.joint s u))
    ⟨∅, by simp⟩
  have hsum : mass L.weight (L.hit s) ≤ 2 ^ s.card * mass L.weight (L.joint s t) := by
    apply (mass_cover L.nonneg s.powerset (L.joint s)
      (fun _ h => split_support hs h)).trans
    have h := sum_le_card_nsmul s.powerset (fun u => mass L.weight (L.joint s u))
      (mass L.weight (L.joint s t)) hm
    simpa only [card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  calc
    _ ≤ (2 ^ s.card * mass L.weight (L.joint s t)) ^ 2 * rad s :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mass_nonneg L.nonneg _) hsum _) (by positivity)
    _ = 4 ^ s.card * (mass L.weight (L.joint s t) ^ 2 * rad s) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm s.card, pow_mul, mul_assoc]
      norm_num
    _ ≤ 4 ^ s.card * (C ^ 2 * (W : ℚ) ^ s.card) :=
      mul_le_mul_of_nonneg_left (L.joint_square hs (mem_powerset.mp ht)) (by positivity)
    _ = _ := by rw [mul_left_comm, ← mul_pow]

/-- An exact sixth-power version of the inverse cube-root saving. -/
theorem two_copy_sixth (hs : Admissible good s) (hW : 0 < W) :
    mass L.weight (L.hit s) ^ 6 * (rad s : ℚ) ^ 2 ≤
      C ^ 6 * ((4 * (W : ℚ)) ^ 3) ^ ((4 * W) ^ 3) := by
  have hA : 0 < (4 * W) ^ 3 := by positivity
  have hsmall := Nat.cast_le (α := ℚ) |>.mpr (absorb_small_primes hs hA)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hsmall
  have hp : 0 < (rad s : ℚ) := Nat.cast_pos.mpr hs.pos
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (mass L.weight (L.hit s) ^ 2 * rad s) ^ 3 := by ring
    _ ≤ (C ^ 2 * (4 * (W : ℚ)) ^ s.card) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (L.two_copy_square hs) _
    _ = C ^ 6 * ((4 * (W : ℚ)) ^ 3) ^ s.card := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm s.card, pow_mul _ 3]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsmall (by positivity)

end Copies

/-- A uniform constant for both single and paired conductors. -/
def budget (C : ℚ) (W : ℕ) : ℚ := C * (4 * (W : ℚ)) ^ ((4 * W) ^ 3)

lemma budget_nonneg (hC : 0 ≤ C) (W : ℕ) : 0 ≤ budget C W := by
  unfold budget
  positivity

namespace Copies
variable (L : Copies Ω good C W)

/-- For every rational t below the cube root of the support, the mass
is at most the fixed budget divided by t when t is positive. -/
theorem two_copy (hs : Admissible good s) (hW : 0 < W) (hC : 0 ≤ C)
    {t : ℚ} (ht : 0 ≤ t) (hc : t ^ 3 ≤ rad s) :
    mass L.weight (L.hit s) * t ≤ budget C W := by
  have h₁ : 1 ≤ (4 * (W : ℚ)) := by
    have hw : (1:ℚ) ≤ W := by exact_mod_cast hW
    linarith
  apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (budget_nonneg hC _)
  rw [mul_pow]
  calc
    _ ≤ mass L.weight (L.hit s) ^ 6 * (rad s : ℚ) ^ 2 := by
      have h := pow_le_pow_left₀ (pow_nonneg ht _) hc 2
      rw [← pow_mul] at h
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := (L.two_copy_sixth hs hW).trans (by
      rw [budget, mul_pow C, ← pow_mul, ← pow_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_right₀ h₁ (by omega))

end Copies

/-- Convert a divisor estimate with the actual multiplicative marking
weights into the marginal input, using only a bound on prime weights. -/
theorem marginal_of_local_weights {m : Ω → ℕ} (w : ℕ → ℕ) (hC : 0 ≤ C)
    (hw : ∀ q, Prime q → good q → w q ≤ W)
    (h : ∀ s, Admissible good s →
      mass μ (fun x => rad s ∣ m x) ≤ C * (∏ q ∈ s, w q : ℕ) / rad s) :
    Marginal good C W μ m := by
  intro s hs
  have hprod : (∏ q ∈ s, w q) ≤ W ^ s.card := by
    rw [← prod_const]
    exact prod_le_prod' fun q hq => hw q (hs q hq).1 (hs q hq).2
  apply ((le_div_iff₀ (Nat.cast_pos.mpr hs.pos)).mp (h s hs)).trans
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hprod) hC

/-- A countable union on a finite space. Select one witnessing index for
each hit, truncate at their maximum and sum the geometric series. -/
theorem geometric_tail (hμ : ∀ x, 0 ≤ μ x) {A : ℚ} (hA : 0 ≤ A)
    {J : ℕ} {E : Ω → Prop} (F : ℕ → Ω → Prop)
    (h : ∀ x, E x → ∃ j ≥ J, F j x)
    (cost : ∀ j ≥ J, mass μ (F j) * (2 ^ j) ^ 3 ≤ A) :
    mass μ E * (2 ^ J) ^ 3 ≤ 2 * A := by
  have finite_bound (n j : ℕ) (hj : J ≤ j) :
      (∑ i ∈ range n, mass μ (F (j+i))) * (2 ^ j) ^ 3 ≤ 2 * A := by
    induction n generalizing j with
    | zero => simpa using (mul_nonneg (show (0:ℚ) ≤ 2 by norm_num) hA)
    | succ n ih =>
      have he := ih (j+1) (Nat.le_succ_of_le hj)
      rw [sum_range_succ', Nat.add_zero, add_mul]
      simp only [← Nat.add_assoc, Nat.add_right_comm j _ 1]
      rw [pow_succ (2:ℚ) j] at he
      linarith only [hA, cost j hj, he]
  have hex (x : Ω) : ∃ i, E x → F (J+i) x := by
    by_cases hx : E x
    · obtain ⟨j,hj,hf⟩ := h x hx
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
      exact ⟨i, fun _ => hf⟩
    · exact ⟨0, fun he => (hx he).elim⟩
  obtain ⟨w,hw⟩ := Classical.axiomOfChoice hex
  let n := univ.sup w + 1
  have sub : mass μ E ≤ ∑ i ∈ range n, mass μ (F (J+i)) := by
    apply mass_cover hμ _ (fun i => F (J+i))
    intro x hx
    exact ⟨w x, mem_range.mpr (Nat.lt_succ_of_le (le_sup (mem_univ x))), hw x hx⟩
  exact (mul_le_mul_of_nonneg_right sub (by positivity)).trans (finite_bound n J le_rfl)

/-- Group 12D consecutive dyadic intervals. At this scale the field count
can grow by a factor of 2 while the per-field bound falls by a factor of 16. -/
def edge (D j : ℕ) : ℕ := 2 ^ (12 * j * D)

lemma exists_band {D J Δ : ℕ} (hD : 0 < D) (hΔ : edge D J ≤ Δ) :
    ∃ j ≥ J, edge D j ≤ Δ ∧ Δ < edge D (j+1) := by
  have hex : ∃ i, Δ < edge D (J+i+1) := by
    refine ⟨Δ, Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) ?_)⟩
    apply le_trans _ (Nat.le_mul_of_pos_right _ hD)
    omega
  let i := Nat.find hex
  have hi : Δ < edge D (J+i+1) := Nat.find_spec hex
  refine ⟨J+i, by omega, ?_, hi⟩
  by_cases h0 : i = 0
  · simpa [h0] using hΔ
  · have hn : ¬ Δ < edge D (J+(i-1)+1) := Nat.find_min hex (show i-1 < i by omega)
    rw [show J + (i-1) + 1 = J+i by omega] at hn
    exact le_of_not_gt hn

/-- Move from a discriminant range to a rational scale for the support. -/
lemma scale_of_discriminant {B D j r : ℕ} (hB : 0 < B) (hD : 0 < D)
    (h : edge D j ≤ B * r ^ D) : (((2 : ℚ) ^ j) ^ 4 / B) ^ 3 ≤ r := by
  have he : ((((2 : ℕ) ^ j) ^ 4) ^ 3) ^ D = edge D j := by
    unfold edge
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring
  have hb : B ≤ (B ^ 3) ^ D := by
    rw [← pow_mul]
    simpa only [pow_one] using Nat.pow_le_pow_right hB (show 1 ≤ 3 * D by omega)
  have hl : (((2 : ℕ) ^ j) ^ 4) ^ 3 ≤ r * B ^ 3 := by
    apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hD) (Nat.zero_le _)
    rw [he, mul_pow, mul_comm (r ^ D)]
    exact h.trans (Nat.mul_le_mul_right _ hb)
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast hl

/-- External arithmetic estimates. Here D is the exponent in the
discriminant estimate, B its multiplicative constant, and K controls the
cumulative count. For ε < 1/(12D), a bound O(Y^(ε+o(1))) implies
the stated integral-power inequality above a fixed cutoff. The type U
can include the base field as part of the index. -/
structure BadFields (U : Type*) (good : ℕ → Prop) where
  bad : U → Prop
  support : U → Finset ℕ
  disc : U → ℕ
  D : ℕ
  B : ℕ
  K : ℚ
  start : ℕ
  degree_pos : 0 < D
  const_pos : 0 < B
  count_nonneg : 0 ≤ K
  primes : ∀ u, bad u → Admissible good (support u)
  discriminant : ∀ u, bad u → disc u ≤ B * rad (support u) ^ D
  sparse : ∀ Y ≥ edge D start, ∃ S : Finset U,
    (S.card : ℚ) ^ (12 * D) ≤ K ^ (12 * D) * Y ∧ ∀ u, bad u → disc u < Y → u ∈ S

namespace BadFields
variable {U : Type*} (F : BadFields U good) (L : Copies Ω good C W)

/-- Test only the support known at the current exposure i. -/
def exceptional (P : ι → Ω → ℕ) (T : ℕ) (x : Ω) :=
  ∃ i u, F.bad u ∧ T ≤ F.disc u ∧ rad (F.support u) ∣ P i x

/-- An upper event depending on the completed conductors. -/
def inBand (j : ℕ) (x : Ω) :=
  ∃ u, F.bad u ∧ edge F.D j ≤ F.disc u ∧ F.disc u < edge F.D (j+1) ∧
    L.hit (F.support u) x

/-- The cumulative arithmetic count at the upper endpoint. -/
theorem endpoint_count {j : ℕ} (hj : F.start ≤ j) :
    ∃ S : Finset U, (S.card : ℚ) ≤ 2 * F.K * 2 ^ j ∧
      ∀ u, F.bad u → F.disc u < edge F.D (j+1) → u ∈ S := by
  have he : edge F.D F.start ≤ edge F.D (j+1) :=
    Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ_of_le hj)))
  obtain ⟨S,hS,mem⟩ := F.sparse _ he
  refine ⟨S,?_,mem⟩
  have hn := F.count_nonneg
  apply le_of_pow_le_pow_left₀ (Nat.mul_ne_zero (by decide : 12 ≠ 0) F.degree_pos.ne')
    (by positivity)
  apply hS.trans
  unfold edge
  rw [Nat.cast_pow, Nat.cast_ofNat, show 2 * F.K * 2 ^ j = F.K * 2 ^ (j+1) by
    rw [pow_succ]; ring, mul_pow, ← pow_mul, show (j+1) * (12*F.D) = 12 * (j+1) * F.D by ring]

theorem one_field (hC : 0 ≤ C) (hW : 0 < W) {j : ℕ} {u : U} (hu : F.bad u)
    (hlo : edge F.D j ≤ F.disc u) :
    mass L.weight (L.hit (F.support u)) * (2 ^ j) ^ 4 ≤ budget C W * F.B := by
  have ht := scale_of_discriminant F.const_pos F.degree_pos (hlo.trans (F.discriminant u hu))
  have he := L.two_copy (F.primes u hu) hW hC (div_nonneg (by positivity) (Nat.cast_nonneg _)) ht
  rw [← mul_div_assoc] at he
  exact (div_le_iff₀ (Nat.cast_pos.mpr F.const_pos)).mp he

theorem band_cost (hC : 0 ≤ C) (hW : 0 < W) {j : ℕ} (hj : F.start ≤ j) :
    mass L.weight (F.inBand L j) * (2 ^ j) ^ 3 ≤ 2 * F.K * (budget C W * F.B) := by
  obtain ⟨S,hS,mem⟩ := F.endpoint_count hj
  let R := S.filter (fun u => F.bad u ∧ edge F.D j ≤ F.disc u)
  have hR : (R.card : ℚ) ≤ 2 * F.K * 2 ^ j :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans hS
  let a := fun u => mass L.weight (L.hit (F.support u))
  have hcover : mass L.weight (F.inBand L j) ≤ ∑ u ∈ R, a u := by
    apply mass_cover L.nonneg _ (fun u => L.hit (F.support u))
    rintro x ⟨u,hu,hlo,hhi,hit⟩
    exact ⟨u, mem_filter.mpr ⟨mem u hu hhi,hu,hlo⟩,hit⟩
  have ha : ∀ u ∈ R, a u * (2 ^ j) ^ 4 ≤ budget C W * F.B := by
    intro u hu
    obtain ⟨hb,hlo⟩ := (mem_filter.mp hu).2
    exact F.one_field L hC hW hb hlo
  have hn := budget_nonneg hC W
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < 2 ^ j by positivity)
  calc
    _ = mass L.weight (F.inBand L j) * (2 ^ j) ^ 4 := by rw [mul_assoc, ← pow_succ]
    _ ≤ (∑ u ∈ R, a u) * (2 ^ j) ^ 4 := mul_le_mul_of_nonneg_right hcover (by positivity)
    _ ≤ (R.card : ℚ) * (budget C W * F.B) := by
      rw [sum_mul, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ ha
    _ ≤ (2 * F.K * 2 ^ j) * (budget C W * F.B) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    _ = _ := by ring

/-- A charge for the union over *all* stages of a possibly adaptive
exposure. The sole condition on P is divisibility into the completed
product, pointwise. No sample is conditioned on future success. -/
theorem exceptional_bound (hC : 0 ≤ C) (hW : 0 < W)
    {J T : ℕ} (hJ : F.start ≤ J) (hT : edge F.D J ≤ T)
    {P : ι → Ω → ℕ} (hP : ∀ i x, P i x ∣ L.left x * L.right x) :
    mass L.weight (F.exceptional P T) * (2 ^ J) ^ 3 ≤ 2 * (2 * F.K * (budget C W * F.B)) := by
  have hn := budget_nonneg hC W
  have hk := F.count_nonneg
  apply geometric_tail L.nonneg (by positivity)
    (F.inBand L) _ (fun _ hj => F.band_cost L hC hW (hJ.trans hj))
  rintro x ⟨i,u,hu,hlo,hd⟩
  obtain ⟨j,hj,h₀,h₁⟩ := exists_band F.degree_pos (hT.trans hlo)
  exact ⟨j,hj,u,hu,h₀,h₁,dvd_trans hd (hP i x)⟩

/-- A version for one completed conductor. -/
theorem single_exceptional_bound (hC : 0 ≤ C) (hW : 0 < W)
    {m : Ω → ℕ} (hμ : ∀ x, 0 ≤ μ x) (hm : Marginal good C W μ m)
    {J T : ℕ} (hJ : F.start ≤ J) (hT : edge F.D J ≤ T)
    {P : ι → Ω → ℕ} (hP : ∀ i x, P i x ∣ m x) :
    mass μ (F.exceptional P T) * (2 ^ J) ^ 3 ≤ 2 * (2 * F.K * (budget C W * F.B)) :=
  F.exceptional_bound (diagonal hμ hm) hC hW hJ hT
    (P := P) (fun i x => dvd_mul_of_dvd_left (hP i x) _)

/-- For every large threshold T, a power saving of T^(-1/(4D)).
Writing it in integral powers avoids any rounding convention. -/
theorem exceptional_power (hC : 0 ≤ C) (hW : 0 < W)
    {T : ℕ} (hT : edge F.D F.start ≤ T)
    {P : ι → Ω → ℕ} (hP : ∀ i x, P i x ∣ L.left x * L.right x) :
    mass L.weight (F.exceptional P T) ^ (4 * F.D) * T ≤
      (32 * F.K * (budget C W * F.B)) ^ (4 * F.D) := by
  obtain ⟨j,hj,hlo,hhi⟩ := exists_band F.degree_pos hT
  have he := F.exceptional_bound L hC hW hj hlo (P := P) hP
  have ht : (T : ℚ) ≤ (((2:ℚ)^j)^3 * 8) ^ (4 * F.D) := by
    have heq : edge F.D (j+1) = (((2:ℕ)^j)^3 * 8) ^ (4 * F.D) := by
      unfold edge
      rw [show 12 * (j+1) * F.D = (j+1) * 3 * (4 * F.D) by ring, pow_mul,
        pow_mul (2:ℕ) (j+1) 3, pow_succ (2:ℕ) j, mul_pow ((2:ℕ)^j)]
      norm_num
    rw [heq] at hhi
    exact_mod_cast hhi.le
  have hn := mass_nonneg L.nonneg (F.exceptional P T)
  apply (mul_le_mul_of_nonneg_left ht (pow_nonneg hn (4 * F.D))).trans
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  linarith only [he]

private lemma grow (q : ℚ) : q < 2 ^ q.num.natAbs := by
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hn : (q.num : ℚ) ≤ q.num.natAbs := by
    rw [← Int.cast_natCast]
    exact Int.cast_le.mpr Int.le_natAbs
  have hh : (q.num.natAbs : ℚ) < 2 ^ q.num.natAbs :=
    by exact_mod_cast (Nat.lt_two_pow_self (n := q.num.natAbs))
  conv_lhs => rw [← q.num_div_den]
  apply (div_lt_iff₀ (Nat.cast_pos.mpr q.den_pos)).mpr
  exact (hn.trans_lt hh).trans_le (le_mul_of_one_le_right (by positivity) hd)

universe u v

/-- Uniform smallness at every sufficiently large cutoff. The cutoff
is chosen before the finite sampling space, its weights, the number of
exposures and the rule for choosing their supports. -/
theorem exceptional_vanishes (hC : 0 ≤ C) (hW : 0 < W) {ε : ℚ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ {Ω : Type u} [Fintype Ω] (L : Copies Ω good C W)
      {ι : Type v} (P : ι → Ω → ℕ), (∀ i x, P i x ∣ L.left x * L.right x) →
        mass L.weight (F.exceptional P T) < ε := by
  let q := (2 * (2 * F.K * (budget C W * F.B))) / ε
  let J := F.start + q.num.natAbs
  have hJ : F.start ≤ J := Nat.le_add_right _ _
  have hq : q < (2 ^ J) ^ 3 := by
    rw [← pow_mul]
    exact (grow q).trans_le (pow_le_pow_right₀ (by norm_num) (by unfold J; omega))
  refine ⟨edge F.D J, ?_⟩
  intro T hT Ω _ M ι P hP
  have he := F.exceptional_bound M hC hW hJ hT (P := P) hP
  have hi := (div_lt_iff₀ hε).mp hq
  rw [mul_comm _ ε] at hi
  exact lt_of_mul_lt_mul_right (he.trans_lt hi) (by positivity)

end BadFields
end Selmer.Support

#print axioms Selmer.Support.split_support
#print axioms Selmer.Support.absorb_small_primes
#print axioms Selmer.Support.marginal_of_local_weights
#print axioms Selmer.Support.Copies.two_copy_square
#print axioms Selmer.Support.Copies.two_copy_sixth
#print axioms Selmer.Support.Copies.two_copy
#print axioms Selmer.Support.geometric_tail
#print axioms Selmer.Support.BadFields.endpoint_count
#print axioms Selmer.Support.BadFields.band_cost
#print axioms Selmer.Support.BadFields.exceptional_bound
#print axioms Selmer.Support.BadFields.single_exceptional_bound
#print axioms Selmer.Support.BadFields.exceptional_power
#print axioms Selmer.Support.BadFields.exceptional_vanishes

