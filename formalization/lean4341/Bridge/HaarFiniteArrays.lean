import Bridge.HaarFiniteColumns
import Bridge.HaarFiniteSwitch

/-!
# From successful arrays to the finite Fourier estimate

The number of columns is chosen before the history or the marked sample.
An array for a character may depend on the history, and different arrays
may overlap. Conditioning on the bits outside an array is represented by a
bijection of the uniform bit space with a product.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

namespace ECPoints.Conductor.HaarFinite

open Filter
open scoped BigOperators Classical

variable {T : Type*} [AddCommGroup T]

/-- An array can be selected before drawing the bits. The identity is required
for each setting of the other bits, with the same leading term throughout. -/
def HasArray {B : Type*} (J l : ℕ) (ψ : AddChar T ℂ) (code : B → T) : Prop :=
  ∃ j ∈ Finset.Icc 1 J, ∃ v : T, ψ v ≠ 1 ∧
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (e : W × BitRows j l ≃ B),
      ∀ w, ColumnIdentity j l ψ v (fun x => code (e (w, x)))

variable [Fintype T]

/-- The same cutoff works for every character, leading term and permitted
number of rows. It does not involve the number of extra bits. -/
theorem arrays_eventually_small (T : Type*) [AddCommGroup T] [Fintype T]
    (J : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l : ℕ in atTop, ∀ (ψ : AddChar T ℂ) (j : ℕ), j ∈ Finset.Icc 1 J →
      ∀ (v : T), ψ v ≠ 1 → ∀ f : BitRows j l → T,
        ColumnIdentity j l ψ v f → ‖𝔼 x, ψ (f x)‖ < δ := by
  rw [eventually_all]
  intro ψ
  rw [eventually_all_finset]
  intro j hj
  rw [eventually_all]
  intro v
  by_cases hv : ψ v ≠ 1
  · filter_upwards [columns_eventually_small (Finset.mem_Icc.mp hj).1 ψ hv hδ] with l hl
    exact fun _ => hl
  · exact Eventually.of_forall fun _ h => False.elim (hv h)

omit [Fintype T] in
/-- Average over the bits outside a selected array. -/
theorem HasArray.sum_le {J l : ℕ} {δ : ℝ}
    (hsmall : ∀ (ψ : AddChar T ℂ) (j : ℕ), j ∈ Finset.Icc 1 J →
      ∀ (v : T), ψ v ≠ 1 → ∀ f : BitRows j l → T,
        ColumnIdentity j l ψ v f → ‖𝔼 x, ψ (f x)‖ < δ)
    {B : Type*} [Fintype B] {ψ : AddChar T ℂ} {code : B → T}
    (h : HasArray J l ψ code) :
    ‖∑ b, ψ (code b)‖ ≤ (Fintype.card B : ℝ) * δ := by
  obtain ⟨j, hj, v, hv, W, _, _, e, he⟩ := h
  have hmean : ‖𝔼 b, ψ (code b)‖ ≤ δ := by
    rw [← Fintype.expect_equiv e (fun z => ψ (code (e z))) (fun b => ψ (code b))
      (fun _ => rfl), mean_prod]
    refine (RCLike.norm_expect_le (K := ℂ)).trans
      (Finset.expect_le Finset.univ_nonempty fun w _ => ?_)
    exact (hsmall ψ j hj v hv _ (he w)).le
  rw [← Fintype.card_mul_expect, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _)

/-- An explicit admissible budget for each nontrivial character. -/
def characterBudget (T : Type*) [Fintype T] (ε : ℝ) : ℝ :=
  (ε / 2) / (Fintype.card T : ℝ)

theorem characterBudget_pos (T : Type*) [Fintype T] [Nonempty T]
    {ε : ℝ} (hε : 0 < ε) : 0 < characterBudget T ε := by
  unfold characterBudget
  positivity

theorem sum_characterBudget_le (T : Type*) [AddCommGroup T] [Fintype T]
    {ε : ℝ} (hε : 0 < ε) :
    (∑ _ψ ∈ nontrivialChars T, characterBudget T ε) ≤ ε / 2 := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (nontrivialChars T)) (fun _ _ _ => (characterBudget_pos T hε).le)) ?_
  rw [Finset.sum_const, Finset.card_univ, AddChar.card_eq, nsmul_eq_mul, characterBudget,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- For each fixed row bound and requested accuracy, all sufficiently many
columns turn the retained-array hypotheses into the Fourier estimate. -/
theorem arrays_supply_fourier (T : Type*) [AddCommGroup T] [Fintype T]
    (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop,
      ∀ {α β H B : Type} [Fintype H] [Fintype B] {S : Set α}, S.Finite →
        ∀ (D : Switches S T H B) (keep : α → Prop) (profile : α → β)
          (active : H → Prop) (seen : H → β) (valid : α → T → Prop),
        (∀ h b, keep (D.draw h b) ↔ active h) →
        (∀ h b, active h → profile (D.draw h b) = seen h) →
        (∀ h b, keep (D.draw h b) → valid (D.draw h b) (D.code h b)) →
        D.discarded keep < ε / 2 →
        (∀ ψ : AddChar T ℂ, ψ ≠ 0 → ∀ h, active h → HasArray J l ψ (D.code h)) →
        FourierEstimate S keep profile valid ε := by
  filter_upwards [arrays_eventually_small T J (characterBudget_pos T hε)] with l hl
  intro α β H B _ _ S hS D keep profile active seen valid hk hp hv hd ha
  refine D.fourierEstimate keep profile active seen hk hp hS valid hv ?_
  have hs : (∑ ψ ∈ nontrivialChars T, D.averagedBias active ψ) ≤ ε / 2 := by
    refine le_trans (Finset.sum_le_sum fun ψ hψ => ?_) (sum_characterBudget_le T hε)
    exact D.averagedBias_le active hS ψ (characterBudget_pos T hε).le
      (fun h hh => (ha ψ (mem_nontrivialChars.mp hψ) h hh).sum_le hl)
  linarith only [hd, hs]

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.arrays_eventually_small
#print axioms ECPoints.Conductor.HaarFinite.HasArray.sum_le
#print axioms ECPoints.Conductor.HaarFinite.arrays_supply_fourier
