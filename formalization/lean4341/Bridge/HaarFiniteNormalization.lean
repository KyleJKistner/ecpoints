import Bridge.HaarFiniteBoxes

/-!
# Comparing a larger counting family with the marked sample

Retained product boxes may be counted with a denominator Z that includes
other homomorphisms as well as all the marked surjections. If the retained
draws inject into the marked sample and its size is at most Z, their
original weights remain dominated. Every initial loss is bounded by the
proportion of the larger family missing from these boxes.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

namespace ECPoints.Conductor.HaarFinite.PreBits

open ECPoints.Statement Selmer Selmer.Boxes Selmer.Conductors
open scoped Classical

variable {α H B : Type*} {S : Set α}

theorem initialLoss_nonneg [Fintype H] (D : PreBits S H B) (hS : S.Finite)
    (keep : α → Prop) : 0 ≤ D.initialLoss keep := by
  let := hS.fintype
  rw [initialLoss, prob_eq_expect hS, uniformExpect, tsum_fintype, tsum_fintype,
    Finset.sum_div, sub_nonneg]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : keep x.1
  · simp only [hx, ↓reduceIte]
    have hd : (D.original x.1 : ℝ) ≤ ((1 / (Nat.card S : ℚ) : ℚ) : ℝ) :=
      Rat.cast_le.mpr (D.dominated x.1)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hd
  · simp [hx]

theorem initialLoss_le [Fintype H] [Fintype B] [Nonempty B] (D : PreBits S H B)
    (hS : S.Finite) (hN : S.Nonempty) (keep : α → Prop) :
    D.initialLoss keep ≤ 1 - ((∑ h, D.weight h : ℚ) : ℝ) := by
  let := hS.fintype
  let : Nonempty S := hN.to_subtype
  have ht : (∑ _x : S, 1 / (Nat.card S : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  rw [initialLoss, prob_eq_expect hS, uniformExpect, tsum_fintype, tsum_fintype,
    Finset.sum_div, ← Finset.sum_sub_distrib, ← D.sum_original, Rat.cast_sum]
  conv_rhs => rw [← ht, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : keep x.1
  · simp [hx]
  · simp only [hx, ↓reduceIte, zero_div, sub_zero, sub_nonneg]
    have hd : (D.original x.1 : ℝ) ≤ ((1 / (Nat.card S : ℚ) : ℚ) : ℝ) :=
      Rat.cast_le.mpr (D.dominated x.1)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hd

variable {D : Type*} {I : D → Type*} {X L : (d : D) → I d → Type*}
  [Fintype D] [∀ d, Fintype (I d)] [∀ d, DecidableEq (I d)]
  [∀ d i, Fintype (X d i)] [∀ d i, DecidableEq (L d i)] [∀ d i, Fintype (L d i)]
  (v : ∀ d i, X d i → L d i)
  (mask : B → ∀ d, (∀ i, L d i) → I d → Bool)
  (mark : Draw X → α) (hmem : ∀ x, mark x ∈ S) (hinj : Function.Injective mark)
  (Z : ℕ) (hpos : 0 < Nat.card S) (hZ : Nat.card S ≤ Z)

/-- Use the archived outside normalization without rescaling the
probabilities supplied by the adaptive search. -/
def ofCountedBoxes : PreBits S (Pair v) B :=
  ofBoxes v mask mark hmem (outsideMass Z X)
    (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun x => by
      rw [mark_mass mark hinj]
      split
      · exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hZ)
      · exact div_nonneg zero_le_one (Nat.cast_nonneg _))

theorem counted_total :
    (∑ h, (ofCountedBoxes v mask mark hmem hinj Z hpos hZ).weight h) =
      Fintype.card (Draw X) / (Z : ℚ) := by
  change (∑ h, paired (outsideMass Z X) v h) = _
  rw [(retained_mass (outsideMass Z X) v).1]
  simp only [atom, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one]

theorem initialLoss_ofCountedBoxes [Fintype B] [Nonempty B] (hS : S.Finite)
    (hN : S.Nonempty) (keep : α → Prop) :
    (ofCountedBoxes v mask mark hmem hinj Z hpos hZ).initialLoss keep ≤
      1 - (Fintype.card (Draw X) : ℝ) / Z := by
  have h := (ofCountedBoxes v mask mark hmem hinj Z hpos hZ).initialLoss_le hS hN keep
  rwa [counted_total, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at h

end ECPoints.Conductor.HaarFinite.PreBits

#print axioms ECPoints.Conductor.HaarFinite.PreBits.initialLoss_nonneg
#print axioms ECPoints.Conductor.HaarFinite.PreBits.initialLoss_le
#print axioms ECPoints.Conductor.HaarFinite.PreBits.counted_total
#print axioms ECPoints.Conductor.HaarFinite.PreBits.initialLoss_ofCountedBoxes
