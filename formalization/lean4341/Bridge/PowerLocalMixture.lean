import Bridge.PowerLocalConditioning

/-!
# Uniform probabilities on finite dependent sums

The weights in the mixture are determined by the fiber sizes. For a
vanishing-probability statement it suffices to bound each contribution by
the corresponding fiber probability, even when some fibers are empty.
-/

noncomputable section
set_option autoImplicit false

namespace ECPoints.PowerLocal.Mixture
open ECPoints.PowerLocal.Conditioning
open Filter Topology

variable {W : Type*}

section Counts
variable {A : W → Type*} (P : ∀ w, A w → Prop)

/-- Decompose an event on the whole sample into the events in its fibers. -/
def eventEquiv :
    {x : Sigma A // P x.1 x.2} ≃ Σ w, Subtype (P w) where
  toFun x := ⟨x.val.1, x.val.2, x.property⟩
  invFun x := ⟨⟨x.1, x.2.val⟩, x.2.property⟩

variable [Fintype W] [∀ w, Finite (A w)]

/-- The denominator for the sigma type itself is Mathlib's `Nat.card_sigma`. -/
theorem card_equiv {B : Type*} (e : B ≃ Sigma A) :
    Nat.card B = ∑ w, Nat.card (A w) :=
  (Nat.card_congr e).trans Nat.card_sigma

theorem card_event :
    Nat.card {x : Sigma A // P x.1 x.2} = ∑ w, Nat.card (Subtype (P w)) :=
  card_equiv (eventEquiv P)

theorem prob_eq_div :
    prob (fun x : Sigma A => P x.1 x.2) =
      (∑ w, (Nat.card (Subtype (P w)) : ℝ)) / ∑ w, (Nat.card (A w) : ℝ) := by
  rw [prob, card_event, Nat.card_sigma, Nat.cast_sum, Nat.cast_sum]

theorem prob_le_sum :
    prob (fun x : Sigma A => P x.1 x.2) ≤ ∑ w, prob (P w) := by
  rw [prob_eq_div P, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun w hw => ?_
  rw [← div_eq_mul_inv]
  cases isEmpty_or_nonempty (A w) with
  | inl h => simp [prob]
  | inr h =>
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr Nat.card_pos)
      (Finset.single_le_sum (f := fun j => (Nat.card (A j) : ℝ)) (fun _ _ => Nat.cast_nonneg _) hw)

end Counts

section Limits
variable {I : Type*} {l : Filter I} [Fintype W] {A : I → W → Type*}
  [∀ x w, Finite (A x w)] (P : ∀ x w, A x w → Prop)
  (h : ∀ w, Tendsto (fun x => prob (P x w)) l (𝓝 0))

include h

theorem tendsto_prob :
    Tendsto (fun x => prob (fun a : Sigma (A x) => P x a.1 a.2)) l (𝓝 0) := by
  refine squeeze_zero (fun x => prob_nonneg _) (fun x => prob_le_sum (P x)) ?_
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum (f := fun w x => prob (P x w)) (a := fun _ => 0)
      Finset.univ (fun w _ => h w))

/-- Transport the event to a sample presented by any equivalent type. -/
theorem tendsto_prob_equiv {B : I → Type*} (e : ∀ x, B x ≃ Sigma (A x))
    (Q : ∀ x, B x → Prop) (hQ : ∀ x b, Q x b ↔ P x (e x b).1 (e x b).2) :
    Tendsto (fun x => prob (Q x)) l (𝓝 0) := by
  refine (tendsto_prob P h).congr' (Eventually.of_forall fun x => ?_)
  have he : Q x = fun b => P x (e x b).1 (e x b).2 := funext fun b => propext (hQ x b)
  exact (prob_equiv (e x) (fun a => P x a.1 a.2)).symm.trans (congrArg prob he.symm)

end Limits

/-- A single limit suffices when the fibers differ only by a positive
rescaling of the real bound. -/
theorem tendsto_prob_rescaled [Fintype W] {T : ℝ → Type*} [∀ X, Finite (T X)]
    (weight : W → ℝ) (hw : ∀ w, 0 < weight w) (P : ∀ X, T X → Prop)
    (h : Tendsto (fun X => prob (P X)) atTop (𝓝 0)) :
    Tendsto (fun X => prob (fun a : Σ w, T (X / weight w) => P (X / weight a.1) a.2))
      atTop (𝓝 0) :=
  tendsto_prob (A := fun X w => T (X / weight w)) (fun X w => P (X / weight w))
    (fun w => h.comp (tendsto_id.atTop_div_const (hw w)))

end ECPoints.PowerLocal.Mixture
