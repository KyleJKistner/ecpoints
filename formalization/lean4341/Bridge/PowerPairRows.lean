import Bridge.PowerPairWeights
import Bridge.HaarFiniteFrequencyTransfer

/-!
# Averaging estimates for the retained records over both complete draws
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ECPoints.Exclusion.Pair
open ECPoints.PowerLocal.Conditioning ECPoints.Conductor.HaarFinite
open ECPoints.Statement Selmer
open scoped Classical

variable {A I : Type} [Fintype A] (tag : A → I)


abbrev classOf (x : A) := {y // tag y = tag x}

theorem row_mass (x : A) (P : A → Prop) :
    (∑ y, if P y then redraw tag (x,y) else 0) =
      prob (fun y : classOf tag x => P y.val) / (Fintype.card A : ℝ) := by
  let C := cell tag (tag x)
  let B := C.filter P
  have hc : Nat.card (classOf tag x) = C.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    rfl
  have h : Nat.card {y : classOf tag x // P y.val} = B.card := by
    let e : {y : classOf tag x // P y.val} ≃ ↥B :=
      { toFun := fun y => ⟨y.val.val,Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,y.val.property⟩, y.property⟩⟩
        invFun := fun z => ⟨⟨z.val,
          (Finset.mem_filter.mp (Finset.mem_filter.mp z.property).1).2⟩,
          (Finset.mem_filter.mp z.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [prob,h,hc]
  trans ∑ _y ∈ B, 1 / (Fintype.card A : ℝ) / C.card
  · unfold B
    rw [Finset.sum_filter]
    change _ = ∑ y ∈ Finset.univ.filter (fun y => tag y = tag x),
      if P y then 1 / (Fintype.card A : ℝ) / C.card else 0
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h1 : P y <;> by_cases h2 : tag y = tag x <;> simp [redraw,h1,h2,C]
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

theorem over_rows (base : A → Prop) (risk failure : A × A → Prop) {C : ℝ} (hc : 0 ≤ C)
    (each : ∀ a, base a → prob (fun b : classOf tag a =>
      failure (a,b.val) ∧ ¬risk (a,b.val)) ≤ C) :
    ∑ z ∈ Finset.univ.filter failure, redraw tag z ≤
      prob (fun a => ¬base a) + (∑ z ∈ Finset.univ.filter risk, redraw tag z) + C := by
  let keep : A × A → Prop := fun z => base z.1 ∧ failure z ∧ ¬risk z
  have low : ∑ z ∈ Finset.univ.filter keep, redraw tag z ≤ C := by
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    refine le_trans (b := ∑ _a : A, C / (Fintype.card A : ℝ)) ?_ ?_
    · refine Finset.sum_le_sum fun a _ => ?_
      refine le_trans (le_of_eq (Eq.trans ?_ (row_mass tag a (fun b => keep (a,b))))) ?_
      · refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : base a ∧ failure (a,y) ∧ ¬risk (a,y) <;>
          simp only [keep,hy,↓reduceIte]
      by_cases ha : base a
      · simp only [keep,ha,true_and]
        exact div_le_div_of_nonneg_right (each a ha) (by positivity)
      · simp only [keep,ha,false_and]
        have hz : prob (fun _ : classOf tag a => False) = 0 := by simp [prob]
        rw [hz,zero_div]
        positivity
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    by_cases he : (Fintype.card A : ℝ) = 0
    · simpa only [he,zero_mul] using hc
    exact (mul_div_cancel₀ C he).le
  refine le_trans ?_ (add_le_add le_rfl low)
  rw [← left tag (fun a => ¬base a)]
  simp only [Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have h := redraw_nonneg tag z
  by_cases h1 : base z.1 <;> by_cases h2 : risk z <;> by_cases h3 : failure z <;>
    simp [keep,h1,h2,h3] <;> linarith

end ECPoints.Exclusion.Pair

#print axioms ECPoints.Exclusion.Pair.row_mass
#print axioms ECPoints.Exclusion.Pair.over_rows
