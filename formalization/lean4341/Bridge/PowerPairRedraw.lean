import Bridge.PowerPairExclusion

/-!
# Drawing a second uniform element within the recorded cell

First draw a uniform element a. Conditional on the value of its tag,
draw b uniformly in the same cell, with replacement. The joint mass
is symmetric, so both marginals equal the original law even when
different cells have different sizes. The sample is allowed to be empty.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ECPoints.Exclusion.Pair
open ECPoints.PowerLocal.Conditioning
open scoped Classical

variable {A : Type} [Fintype A] {I : Type*} (tag : A → I)

def cell (i : I) := Finset.univ.filter (fun a => tag a = i)

def redraw (r : A × A) : ℝ :=
  if tag r.2 = tag r.1 then (1 / (Fintype.card A : ℝ)) / (cell tag (tag r.1)).card else 0

theorem redraw_nonneg (r : A × A) : 0 ≤ redraw tag r := by
  unfold redraw
  split <;> positivity

theorem swap (x y : A) : redraw tag (y,x) = redraw tag (x,y) := by
  by_cases h : tag x = tag y
  · simp [redraw,h]
  · simp [redraw,h,Ne.symm h]

theorem row (x : A) : ∑ y, redraw tag (x,y) = 1 / (Fintype.card A : ℝ) := by
  have hp : 0 < ((cell tag (tag x)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x,by simp [cell]⟩)
  simp only [redraw,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_div_cancel₀ _ hp.ne'

theorem left (P : A → Prop) :
    ∑ r ∈ (Finset.univ : Finset (A × A)).filter (fun r => P r.1), redraw tag r =
      prob P := by
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  apply Eq.trans (b:=∑ a : A, if P a then 1 / (Fintype.card A : ℝ) else 0)
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : P a <;> simp [ha,row]
  simp only [← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,prob,Nat.card_eq_fintype_card,Fintype.card_subtype]
  ring

theorem right (P : A → Prop) :
    ∑ r ∈ (Finset.univ : Finset (A × A)).filter (fun r => P r.2), redraw tag r =
      prob P := by
  rw [← left tag P,Finset.sum_filter,Finset.sum_filter,Fintype.sum_prod_type,
    Fintype.sum_prod_type,Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg (fun z : ℝ => if P x then z else 0) (swap tag x y)

end ECPoints.Exclusion.Pair
#print axioms ECPoints.Exclusion.Pair.left
#print axioms ECPoints.Exclusion.Pair.right
