import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite local signs for cubic fields

This module works from the local mass alternatives of
`text/cubic/Local_Signs.txt` §§2–5. The application takes the counting theorem,
the local root number formulas, dyadic and triadic cancellation, and the parity
interpretation as inputs. The formulas for odd multiplicative reduction are
also in `SYNTHESIS.md`.

The extra conclusion is a lower bound for the distance from one half for
*every* finite product of such local means, including odd additive factors.
For totally ramified cubic fields at 3 the masses within that type have
numerators 9, 9, 3, 1, 1, 1, 1, 1, 1 over 27. At 2 there is just one field.
See Taniguchi–Thorne, arXiv:1102.2914, §6.2, p. 26.
-/

open Finset
noncomputable section
namespace ECPoints.LocalProduct

/-- Signed integer mass after clearing a common denominator. -/
def signed {ι : Type*} (s : Finset ι) (w : ι → ℤ) (neg : ι → Bool) : ℤ :=
  ∑ i ∈ s, if neg i then -w i else w i

theorem signed_eq {ι : Type*} (s : Finset ι) (w : ι → ℤ) (neg : ι → Bool) :
    signed s w neg = (∑ i ∈ s, w i) - 2 * ∑ i ∈ s, if neg i then w i else 0 := by
  rw [signed, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split <;> ring

/-- An odd common denominator for a probability distribution rules out
exact cancellation under any choice of signs. -/
theorem signed_odd {ι : Type*} (s : Finset ι) (w : ι → ℤ) (neg : ι → Bool)
    (h : Odd (∑ i ∈ s, w i)) : Odd (signed s w neg) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k - ∑ i ∈ s, if neg i then w i else 0, ?_⟩
  rw [signed_eq, hk]
  ring

theorem signed_bounds {ι : Type*} (s : Finset ι) (w : ι → ℤ) (neg : ι → Bool)
    (h : Odd (∑ i ∈ s, w i)) (hw : ∀ i ∈ s, 0 ≤ w i) :
    1 ≤ |signed s w neg| ∧ |signed s w neg| ≤ ∑ i ∈ s, w i := by
  constructor
  · apply Int.one_le_abs
    intro heq
    have h' := signed_odd s w neg h
    rw [heq, Int.odd_iff] at h'
    norm_num at h'
  · unfold signed
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i hi
    split <;> simp [abs_of_nonneg (hw i hi)]

/-- The mass denominator after multiplying all cubic masses by p². -/
def D (p : ℕ) : ℝ := (p : ℝ)^2 + p + 1

/-- Only the odd additive case needs this extra denominator. -/
def c (p : ℕ) : ℤ := if p = 3 then 27 else 1

theorem c_odd (p : ℕ) : Odd (c p) := by
  rw [Int.odd_iff]
  unfold c
  split <;> norm_num

theorem c_ge (p : ℕ) : (1 : ℝ) ≤ c p := by
  unfold c
  split <;> norm_num

theorem D_ge (p : ℕ) (hp : 2 ≤ p) : 7 ≤ D p := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold D
  nlinarith

/-- Inputs after evaluating the three unramified types.
In the even case r combines the partial and total ramification contributions.
The wild case uses cancellation of the partial term, leaving only a signed
total-ramification contribution. -/
inductive LocalLaw (p : ℕ) : ℝ → Prop
  | even (r : ℝ) (lo : -((p : ℝ) + 1) ≤ r) (hi : r ≤ (p : ℝ) + 1) :
      LocalLaw p (((p : ℝ)^2 + r) / D p)
  | split : LocalLaw p ((1 - (p : ℝ)) / D p)
  | nonsplit : LocalLaw p ((1 + (p : ℝ)) / D p)
  | wild {ι : Type} (s : Finset ι) (w : ι → ℤ) (neg : ι → Bool)
      (place : p = 2 ∨ p = 3) (hw : ∀ i ∈ s, 0 ≤ w i)
      (mass : ∑ i ∈ s, w i = c p) :
      LocalLaw p ((signed s w neg : ℝ) / ((c p : ℝ) * D p))

/-- The inequality for the split multiplicative factor uses integrality
of p. On the real interval between 2.5 and 3 the inequality reverses. -/
theorem split_bound (p : ℕ) (hp : 2 ≤ p) :
    -(2 / 13 : ℝ) * D p ≤ 1 - (p : ℝ) := by
  rcases eq_or_lt_of_le hp with h | h
  · subst p
    norm_num [D]
  · have hp' : (3 : ℝ) ≤ p := by exact_mod_cast Nat.succ_le_of_lt h
    unfold D
    nlinarith

private theorem ordinary_bounds (p : ℕ) (hp : 2 ≤ p) (n : ℝ)
    (lo : -(2 / 13 : ℝ) * D p ≤ n) (hi : n ≤ D p) (mag : 1 ≤ |n|) :
    -(2 / 13 : ℝ) ≤ n / D p ∧ n / D p ≤ 1 ∧
      1 / ((c p : ℝ) * D p) ≤ |n / D p| := by
  have hd : 0 < D p := by linarith [D_ge p hp]
  refine ⟨(le_div_iff₀ hd).mpr lo, (div_le_iff₀ hd).mpr ?_, ?_⟩
  · simpa using hi
  · rw [abs_div, abs_of_pos hd]
    have hcd : D p ≤ (c p : ℝ) * D p := le_mul_of_one_le_left hd.le (c_ge p)
    exact (one_div_le_one_div_of_le hd hcd).trans (div_le_div_of_nonneg_right mag hd.le)

theorem local_bounds {p : ℕ} {μ : ℝ} (hp : 2 ≤ p) (hl : LocalLaw p μ) :
    -(2 / 13 : ℝ) ≤ μ ∧ μ ≤ 1 ∧ 1 / ((c p : ℝ) * D p) ≤ |μ| := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hd := D_ge p hp
  cases hl with
  | even r lo hi =>
    have h : 1 ≤ (p : ℝ)^2 + r := by nlinarith
    apply ordinary_bounds p hp
    · linarith
    · unfold D
      linarith
    · exact h.trans (le_abs_self _)
  | split =>
    apply ordinary_bounds p hp _ (split_bound p hp)
    · linarith
    · exact le_trans (by linarith) (neg_le_abs _)
  | nonsplit =>
    apply ordinary_bounds p hp
    · linarith
    · unfold D
      nlinarith
    · exact le_trans (by linarith) (le_abs_self _)
  | wild s w neg _ hw mass =>
    obtain ⟨h1, h2⟩ := signed_bounds s w neg (mass.symm ▸ c_odd p) hw
    rw [mass] at h2
    have hu : |(signed s w neg : ℝ)| ≤ c p := by exact_mod_cast h2
    have hl : (1 : ℝ) ≤ |(signed s w neg : ℝ)| := by exact_mod_cast h1
    have hc : (0 : ℝ) < c p := by linarith [c_ge p]
    have hcd : (0 : ℝ) < c p * D p := mul_pos hc (by linarith)
    have h7 := mul_le_mul_of_nonneg_left hd hc.le
    constructor
    · apply (le_div_iff₀ hcd).mpr
      linarith [(abs_le.mp hu).1]
    constructor
    · apply (div_le_iff₀ hcd).mpr
      linarith [(abs_le.mp hu).2]
    · rw [abs_div, abs_of_pos hcd]
      exact div_le_div_of_nonneg_right hl hcd.le

/-- For any family of signed means in [-r, 1], the product stays in the
same interval. Negative products may have several negative factors. -/
theorem prod_interval {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hf : ∀ i ∈ s, -r ≤ f i ∧ f i ≤ 1) :
    -r ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ 1 := by
  refine prod_induction f (fun a => -r ≤ a ∧ a ≤ 1) ?_ ⟨by linarith, le_rfl⟩ hf
  rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
  constructor
  · rcases le_total a 0 with h | h
    · linarith [mul_le_mul_of_nonpos_left hb' h]
    · linarith [mul_le_mul_of_nonneg_left hb h, mul_le_mul_of_nonneg_left ha' hr₀]
  · rcases le_total a 0 with h | h
    · have hb₀ : -1 ≤ b := by linarith
      linarith [mul_le_mul_of_nonpos_left hb₀ h]
    · linarith [mul_le_mul_of_nonneg_left hb' h]

/-- The extra factor of 27 occurs at most once, even in an arbitrarily
large finite set of primes. -/
def gapDen (s : Finset ℕ) : ℝ :=
  (if 3 ∈ s then (27 : ℝ) else 1) * ∏ p ∈ s, D p

theorem gapDen_eq (s : Finset ℕ) :
    gapDen s = ∏ p ∈ s, ((c p : ℝ) * D p) := by
  rw [gapDen, prod_mul_distrib]
  have h : (∏ p ∈ s, (c p : ℝ)) = if 3 ∈ s then (27 : ℝ) else 1 := by
    simp [c, prod_ite_eq']
  rw [h]

theorem product_bounds (s : Finset ℕ) (μ : ℕ → ℝ)
    (law : ∀ p ∈ s, 2 ≤ p ∧ LocalLaw p (μ p)) :
    -(2 / 13 : ℝ) ≤ ∏ p ∈ s, μ p ∧ ∏ p ∈ s, μ p ≤ 1 ∧
      0 < 1 / gapDen s ∧ 1 / gapDen s ≤ |∏ p ∈ s, μ p| := by
  have h := fun p hp => local_bounds (law p hp).1 (law p hp).2
  obtain ⟨lo, hi⟩ := prod_interval s μ (2/13) (by norm_num) (by norm_num)
    (fun p hp => ⟨(h p hp).1, (h p hp).2.1⟩)
  have hpos (p) (hp : p ∈ s) : (0 : ℝ) < (c p : ℝ) * D p :=
    mul_pos (by linarith [c_ge p]) (by linarith [D_ge p (law p hp).1])
  refine ⟨lo, hi, ?_, ?_⟩
  · rw [gapDen_eq]
    exact one_div_pos.mpr (prod_pos hpos)
  · rw [abs_prod, gapDen_eq]
    have hprod := prod_le_prod
      (f := fun p => 1 / ((c p : ℝ) * D p)) (g := fun p => |μ p|) (s := s)
      (fun p hp => (one_div_pos.mpr (hpos p hp)).le) (fun p hp => (h p hp).2.2)
    simpa only [prod_div_distrib, prod_const_one] using hprod

/-- Averaging the two signatures with probabilities 1/4 and 3/4.
The variable M stands for the product of the finite means. -/
theorem signature_average (M : ℝ) :
    (1 / 4) * ((1 - M) / 2) + (3 / 4) * ((1 + M) / 2) = 1 / 2 + M / 4 := by
  ring

/-- A quantitative obstruction to parity balance in cubic discriminant
order. The assumption `average` is the interface to the arithmetic
theorems. No estimate on the frequency of gain at least two enters. -/
theorem parity_bias (s : Finset ℕ) (μ : ℕ → ℝ) (P : ℝ)
    (law : ∀ p ∈ s, 2 ≤ p ∧ LocalLaw p (μ p))
    (average : P = 1 / 2 + (∏ p ∈ s, μ p) / 4) :
    6 / 13 ≤ P ∧ P ≤ 3 / 4 ∧ P ≠ 1 / 2 ∧
      1 / (4 * gapDen s) ≤ |P - 1 / 2| := by
  obtain ⟨lo, hi, hpos, hgap⟩ := product_bounds s μ law
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · intro heq
    have hz : ∏ p ∈ s, μ p = 0 := by linarith
    rw [hz, abs_zero] at hgap
    linarith
  · rw [average, add_sub_cancel_left, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num),
      mul_comm (4 : ℝ), ← div_div]
    exact div_le_div_of_nonneg_right hgap (by norm_num)

/-- The same nonvanishing rules out balance within either signature. -/
theorem signature_bias (s : Finset ℕ) (μ : ℕ → ℝ)
    (law : ∀ p ∈ s, 2 ≤ p ∧ LocalLaw p (μ p)) :
    (1 + ∏ p ∈ s, μ p) / 2 ≠ 1 / 2 ∧ (1 - ∏ p ∈ s, μ p) / 2 ≠ 1 / 2 := by
  obtain ⟨_, _, hpos, hgap⟩ := product_bounds s μ law
  have hn : ∏ p ∈ s, μ p ≠ 0 := abs_pos.mp (hpos.trans_le hgap)
  constructor <;> intro heq <;> apply hn <;> linarith

/-- The analytic step requires a mean bound on the *complex odd*
subfamily. Here a is its simple-zero fraction, m is an upper bound for
its mean, and L is the corresponding lower bound for the whole family.
The caller must justify the passage to limiting bounds and the arithmetic
implication from a simple zero to one new rank. -/
theorem conditional_exact_one {M a m L : ℝ} (hM : -(2 / 13 : ℝ) ≤ M)
    (hodd : 3 - 2 * a ≤ m) (hmean : m ≤ 5 / 2)
    (hcount : 3 / 8 * (1 + M) * a ≤ L) :
    11 / 26 ≤ (1 + M) / 2 ∧ 1 / 4 ≤ a ∧ 33 / 416 ≤ L := by
  have ha : 1 / 4 ≤ a := by linarith
  refine ⟨by linarith, ha, ?_⟩
  have hl : 33 / 104 ≤ 3 / 8 * (1 + M) := by linarith
  have hprod := mul_le_mul hl ha (by norm_num) (by linarith)
  linarith

/-- Explicit normalized wild weights for the table cited above, in units
of 1/27. Only indices 0 through 8 are used. -/
def w3 (i : ℕ) : ℤ := if i < 2 then 9 else if i = 2 then 3 else 1

theorem wild_three (neg : ℕ → Bool) :
    LocalLaw 3 ((signed (range 9) w3 neg : ℝ) / (27 * 13)) := by
  have h : LocalLaw 3 ((signed (range 9) w3 neg : ℝ) / ((c 3 : ℝ) * D 3)) := by
    apply LocalLaw.wild _ _ _ (Or.inr rfl)
    · intro i _
      unfold w3
      split
      · norm_num
      · split <;> norm_num
    · norm_num [c, w3, sum_range_succ]
  norm_num [c, D] at h ⊢
  exact h

theorem wild_two (neg : Bool) :
    LocalLaw 2 ((if neg then (-1 : ℝ) else 1) / 7) := by
  have h : LocalLaw 2 ((signed (range 1) (fun _ => 1) (fun _ => neg) : ℝ) /
      ((c 2 : ℝ) * D 2)) := by
    apply LocalLaw.wild _ _ _ (Or.inl rfl)
    · intro i _
      norm_num
    · norm_num [c]
  norm_num [c, D, signed, Int.cast_ite] at h
  exact h

/-- Away from the exceptional split multiplicative value at 3 the
lower local bound improves to -1/7. -/
theorem away_from_split_three {p : ℕ} {μ : ℝ} (hp : 2 ≤ p) (hl : LocalLaw p μ)
    (hex : p = 3 → μ ≠ -(2 / 13 : ℝ)) : -(1 / 7 : ℝ) ≤ μ := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hd := D_ge p hp
  have hd' : 0 < D p := by linarith
  cases hl with
  | even r lo hi =>
    apply (le_div_iff₀ hd').mpr
    nlinarith
  | split =>
    by_cases h : p = 3
    · subst p
      exact False.elim (hex rfl (by norm_num [D]))
    apply (le_div_iff₀ hd').mpr
    rcases eq_or_lt_of_le hp with heq | hlt
    · subst p
      norm_num [D]
    have hp₄ : 4 ≤ p := by omega
    have hp₄' : (4 : ℝ) ≤ p := by exact_mod_cast hp₄
    unfold D
    nlinarith
  | nonsplit =>
    apply (le_div_iff₀ hd').mpr
    linarith
  | wild s w neg _ hw mass =>
    have hu := (signed_bounds s w neg (mass.symm ▸ c_odd p) hw).2
    rw [mass] at hu
    have hu' : |(signed s w neg : ℝ)| ≤ c p := by exact_mod_cast hu
    have hc : (0 : ℝ) < c p := by linarith [c_ge p]
    apply (le_div_iff₀ (mul_pos hc hd')).mpr
    linarith [(abs_le.mp hu').1, mul_le_mul_of_nonneg_left hd hc.le]

theorem refined_lower (s : Finset ℕ) (μ : ℕ → ℝ)
    (law : ∀ p ∈ s, 2 ≤ p ∧ LocalLaw p (μ p))
    (hex : 3 ∈ s → μ 3 ≠ -(2 / 13 : ℝ)) :
    13 / 28 ≤ 1 / 2 + (∏ p ∈ s, μ p) / 4 := by
  have h : ∀ p ∈ s, -(1 / 7 : ℝ) ≤ μ p ∧ μ p ≤ 1 := by
    intro p hp
    obtain ⟨hp', hl⟩ := law p hp
    refine ⟨away_from_split_three hp' hl ?_, (local_bounds hp' hl).2.1⟩
    rintro rfl
    exact hex hp
  have hl := (prod_interval s μ (1/7) (by norm_num) (by norm_num) h).1
  linarith

private theorem prod_one_forces_factors (s : Finset ℕ) (μ : ℕ → ℝ)
    (law : ∀ p ∈ s, 2 ≤ p ∧ LocalLaw p (μ p))
    (hone : ∏ p ∈ s, μ p = 1) : ∀ p ∈ s, μ p = 1 := by
  intro p hp
  obtain ⟨lo, hi, _, _⟩ := product_bounds (s.erase p) μ
    (fun i hi => law i (mem_of_mem_erase hi))
  obtain ⟨lp, up, _⟩ := local_bounds (law p hp).1 (law p hp).2
  rw [← mul_prod_erase s μ hp] at hone
  rcases le_total (μ p) 0 with h | h
  · linarith [mul_le_mul_of_nonpos_left lo h]
  · linarith [mul_le_mul_of_nonneg_left hi h]

theorem lower_endpoint_iff (s : Finset ℕ) (μ : ℕ → ℝ)
    (law : ∀ p ∈ s, 2 ≤ p ∧ LocalLaw p (μ p)) :
    1 / 2 + (∏ p ∈ s, μ p) / 4 = 6 / 13 ↔
      3 ∈ s ∧ μ 3 = -(2 / 13 : ℝ) ∧ (∀ p ∈ s.erase 3, μ p = 1) := by
  constructor
  · intro heq
    have h3 : 3 ∈ s := by
      by_contra hn
      linarith [refined_lower s μ law (fun h => False.elim (hn h))]
    have hμ : μ 3 = -(2 / 13 : ℝ) := by
      by_contra hn
      linarith [refined_lower s μ law (fun _ => hn)]
    refine ⟨h3, hμ, prod_one_forces_factors _ μ (fun i hi => law i (mem_of_mem_erase hi)) ?_⟩
    rw [← mul_prod_erase s μ h3, hμ] at heq
    linarith
  · rintro ⟨h3, hμ, hrest⟩
    rw [← mul_prod_erase s μ h3, hμ, prod_eq_one hrest]
    norm_num

theorem upper_endpoint_iff (s : Finset ℕ) (μ : ℕ → ℝ)
    (law : ∀ p ∈ s, 2 ≤ p ∧ LocalLaw p (μ p)) :
    1 / 2 + (∏ p ∈ s, μ p) / 4 = 3 / 4 ↔ (∀ p ∈ s, μ p = 1) := by
  constructor
  · intro heq
    exact prod_one_forces_factors s μ law (by linarith)
  · intro h
    rw [prod_eq_one h]
    norm_num

end ECPoints.LocalProduct
