import Bridge.HaarFiniteFourier

/-!
# Fair switches with a retained subdistribution

A retained history has the same weight for each setting of its fair bits.
Weights use one point of the original uniform sample as the unit. Several
histories may produce the same marked map. Its total retained weight is at
most one. Complete the missing weight by uniform matrix noise, so that
every nontrivial character still sees only the retained histories.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

namespace ECPoints.Conductor.HaarFinite

open ECPoints.Statement
open scoped Classical

variable {α β T H B : Type*} [Fintype H] [Fintype B] [AddCommGroup T] [Fintype T]
    {S : Set α}

/-- A history is sampled before the independent uniform setting in B.
The last condition is domination of its marginal by the original law. -/
structure Switches (S : Set α) (T H B : Type*) [Fintype H] [Fintype B] where
  weight : H → ℝ
  draw : H → B → α
  code : H → B → T
  mem : ∀ h b, draw h b ∈ S
  nonneg : ∀ h, 0 ≤ weight h
  dominated : ∀ x, (∑ h, ∑ b, if draw h b = x then weight h else 0) ≤ 1

namespace Switches

variable (D : Switches S T H B)

/-- Total retained weight of one original point, in units of its own mass. -/
def retained (x : α) : ℝ := ∑ h, ∑ b, if D.draw h b = x then D.weight h else 0

/-- Missing mass in the selected dimension, without conditioning. -/
def discarded (keep : α → Prop) : ℝ :=
  uniformExpect S fun x => if keep x then 1 - D.retained x else 0

private def raw (x : α) (t : T) : ℝ :=
  ∑ h, ∑ b, if D.draw h b = x ∧ D.code h b = t then D.weight h else 0

omit [AddCommGroup T] in
private theorem sum_raw (x : α) : ∑ t, D.raw x t = D.retained x := by
  unfold raw retained
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hx : D.draw h b = x <;> simp [hx]

omit [AddCommGroup T] [Fintype T] in
private theorem raw_nonneg (x : α) (t : T) : 0 ≤ D.raw x t := by
  refine Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun b _ => ?_
  split
  · exact D.nonneg h
  · exact le_rfl

/-- Uniform filling is invisible to every nontrivial character. -/
def kernel : Kernel α T where
  weight x t := D.raw x t + (1 - D.retained x) / (Fintype.card T : ℝ)
  nonneg x t := add_nonneg (D.raw_nonneg x t)
    (div_nonneg (sub_nonneg.mpr (D.dominated x)) (Nat.cast_nonneg _))
  total x := by
    rw [Finset.sum_add_distrib, sum_raw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    ring

omit [AddCommGroup T] [Fintype T] in
private theorem raw_zero_of_invalid (keep : α → Prop) (valid : α → T → Prop)
    (hp : ∀ h b, keep (D.draw h b) → valid (D.draw h b) (D.code h b))
    {x : α} {t : T} (hk : keep x) (hv : ¬valid x t) : D.raw x t = 0 := by
  refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun b _ => ite_eq_right ?_
  rintro ⟨rfl, rfl⟩
  exact hv (hp h b hk)

/-- Presentation errors cost at most the discarded mass in this dimension. -/
theorem failure_le_discarded (hS : S.Finite) (keep : α → Prop) (valid : α → T → Prop)
    (hp : ∀ h b, keep (D.draw h b) → valid (D.draw h b) (D.code h b)) :
    failure S keep valid D.kernel ≤ D.discarded keep := by
  let := hS.fintype
  simp only [failure, discarded, uniformExpect, tsum_fintype]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
  by_cases hk : keep x.1
  · rw [ite_eq_left hk]
    have hm : (∑ _t : T, (1 - D.retained x.1) / (Fintype.card T : ℝ)) =
        1 - D.retained x.1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    refine le_trans ?_ hm.le
    refine Finset.sum_le_sum fun t _ => ?_
    split
    · next h =>
      simp only [kernel, D.raw_zero_of_invalid keep valid hp hk h.2, zero_add, le_refl]
    · exact div_nonneg (sub_nonneg.mpr (D.dominated x.1)) (Nat.cast_nonneg _)
  · simp [hk]

private theorem kernel_char (x : α) (ψ : AddChar T ℂ) (hψ : ψ ≠ 0) :
    (∑ t, (D.kernel.weight x t : ℂ) * ψ t) =
      ∑ h, ∑ b, if D.draw h b = x then (D.weight h : ℂ) * ψ (D.code h b) else 0 := by
  simp only [kernel, Complex.ofReal_add, add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, AddChar.sum_eq_zero_iff_ne_zero.mpr hψ, mul_zero, add_zero]
  simp only [raw, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hx : D.draw h b = x <;> simp [hx, apply_ite Complex.ofReal, ite_mul]

omit [AddCommGroup T] [Fintype T] in
private theorem sum_at_draw {R : Type*} [AddCommMonoid R] [Fintype S]
    (h : H) (b : B) (f : α → R) :
    (∑ x : S, if D.draw h b = x.1 then f x.1 else 0) = f (D.draw h b) := by
  rw [Finset.sum_eq_single (⟨D.draw h b, D.mem h b⟩ : S)]
  · simp
  · exact fun x _ hx => ite_eq_right (fun e => hx (Subtype.ext e.symm))
  · simp

omit [AddCommGroup T] [Fintype T] in
theorem total_le (hS : S.Finite) :
    (∑ h, D.weight h * (Fintype.card B : ℝ)) ≤ (Nat.card S : ℝ) := by
  let := hS.fintype
  have ht : (∑ x : S, D.retained x.1) = ∑ h, D.weight h * (Fintype.card B : ℝ) := by
    unfold retained
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    simp_rw [D.sum_at_draw h _ (fun _ => D.weight h)]
    simp [mul_comm]
  rw [← ht]
  exact (Finset.sum_le_sum (fun (x : S) _ => D.dominated x.1)).trans
    (by simp [Nat.card_eq_fintype_card])

variable (keep : α → Prop) (profile : α → β) (active : H → Prop) (seen : H → β)
  (hkeep : ∀ h b, keep (D.draw h b) ↔ active h)
  (hprofile : ∀ h b, active h → profile (D.draw h b) = seen h)

include hkeep hprofile in
/-- The profile indicator can be taken outside the average over fair bits. -/
theorem charBias_eq (hS : S.Finite) (ψ : AddChar T ℂ) (hψ : ψ ≠ 0) (P : β → Prop) :
    charBias S keep profile D.kernel ψ P =
      (∑ h, if active h ∧ P (seen h) then
        (D.weight h : ℂ) * ∑ b, ψ (D.code h b) else 0) / (Nat.card S : ℂ) := by
  let := hS.fintype
  have each (x : S) :
      (if keep x.1 ∧ P (profile x.1) then
        ∑ t, (D.kernel.weight x.1 t : ℂ) * ψ t else 0) =
      ∑ h, ∑ b, if D.draw h b = x.1 then
        (if keep x.1 ∧ P (profile x.1) then (D.weight h : ℂ) * ψ (D.code h b) else 0)
        else 0 := by
    by_cases hx : keep x.1 ∧ P (profile x.1)
    · simp only [hx]
      exact D.kernel_char x.1 ψ hψ
    · simp [hx]
  rw [charBias, tsum_fintype]
  congr 1
  simp_rw [each]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  have he (b : B) := D.sum_at_draw h b (fun x =>
    if keep x ∧ P (profile x) then (D.weight h : ℂ) * ψ (D.code h b) else 0)
  simp_rw [he]
  by_cases ha : active h
  · simp [hkeep, ha, fun b => hprofile h b ha, Finset.mul_sum]
  · simp [hkeep, ha]

/-- Absolute character error after averaging over retained histories. -/
def averagedBias (active : H → Prop) (ψ : AddChar T ℂ) : ℝ :=
  (∑ h, if active h then D.weight h * ‖∑ b, ψ (D.code h b)‖ else 0) /
    (Nat.card S : ℝ)

include hkeep hprofile in
theorem charBias_le (hS : S.Finite) (ψ : AddChar T ℂ) (hψ : ψ ≠ 0) (P : β → Prop) :
    ‖charBias S keep profile D.kernel ψ P‖ ≤ D.averagedBias active ψ := by
  rw [D.charBias_eq keep profile active seen hkeep hprofile hS ψ hψ P, norm_div,
    Complex.norm_natCast, averagedBias]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun h _ => ?_
  by_cases ha : active h
  · by_cases hp : P (seen h)
    · simp [ha, hp, abs_of_nonneg (D.nonneg h)]
    · simp [ha, hp, mul_nonneg (D.nonneg h) (norm_nonneg _)]
  · simp [ha]

omit [Fintype T] in
/-- A uniform estimate over the fair bits, only on active histories,
suffices. There is no normalization by the number of active histories. -/
theorem averagedBias_le (hS : S.Finite) (ψ : AddChar T ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hb : ∀ h, active h → ‖∑ b, ψ (D.code h b)‖ ≤ (Fintype.card B : ℝ) * δ) :
    D.averagedBias active ψ ≤ δ := by
  have htotal := mul_le_mul_of_nonneg_right (D.total_le hS) hδ
  rw [Finset.sum_mul] at htotal
  have hh : (∑ h, if active h then D.weight h * ‖∑ b, ψ (D.code h b)‖ else 0) ≤
      (Nat.card S : ℝ) * δ := by
    refine le_trans (Finset.sum_le_sum fun h _ => ?_) htotal
    rw [mul_assoc]
    by_cases ha : active h
    · rw [ite_eq_left ha]
      exact mul_le_mul_of_nonneg_left (hb h ha) (D.nonneg h)
    · rw [ite_eq_right ha]
      exact mul_nonneg (D.nonneg h) (mul_nonneg (Nat.cast_nonneg _) hδ)
  unfold averagedBias
  by_cases hc : Nat.card S = 0
  · simpa [hc] using hδ
  · rw [div_le_iff₀ (by positivity), mul_comm δ]
    exact hh

include hkeep hprofile in
/-- A retained switch experiment supplies the finite Fourier input. The
discarded mass is charged once, independently of the number of characters. -/
theorem fourierEstimate (hS : S.Finite) (valid : α → T → Prop)
    (hp : ∀ h b, keep (D.draw h b) → valid (D.draw h b) (D.code h b))
    {ε : ℝ} (hloss : D.discarded keep + ∑ ψ ∈ nontrivialChars T,
      D.averagedBias active ψ < ε) :
    FourierEstimate S keep profile valid ε := by
  refine ⟨D.kernel, D.averagedBias active, ?_, ?_⟩
  · exact (add_le_add (D.failure_le_discarded hS keep valid hp) le_rfl).trans_lt hloss
  · exact D.charBias_le keep profile active seen hkeep hprofile hS

end Switches

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.Switches.failure_le_discarded
#print axioms ECPoints.Conductor.HaarFinite.Switches.charBias_eq
#print axioms ECPoints.Conductor.HaarFinite.Switches.averagedBias_le
#print axioms ECPoints.Conductor.HaarFinite.Switches.fourierEstimate
