import Bridge.PowerPairRedraw
import Bridge.HaarFiniteNormalization

/-!
# Rational weights for the paired experiment

The signal is observed on a uniform first draw and a uniform conditional
second draw. This step includes the bad rows, with their original weights.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ECPoints.Exclusion.Pair
open ECPoints.PowerLocal.Conditioning ECPoints.Conductor.HaarFinite
open ECPoints.Statement Selmer
open scoped Classical

variable {A I : Type} [Fintype A] (tag : A → I)


def weight (r : A × A) : ℚ :=
  if tag r.2 = tag r.1 then (1 / (Fintype.card A : ℚ)) / (cell tag (tag r.1)).card else 0

theorem cast_weight (r : A × A) : (weight tag r : ℝ) = redraw tag r := by
  unfold weight redraw
  split <;> simp

theorem cast_mass (P : A × A → Prop) :
    (Support.mass (weight tag) P : ℝ) =
      ∑ r ∈ Finset.univ.filter P, redraw tag r := by
  rw [Support.mass,← Finset.sum_filter,Rat.cast_sum]
  exact Finset.sum_congr rfl fun r _ => cast_weight tag r

theorem weight_row (a : A) :
    ∑ b, weight tag (a,b) = 1 / (Fintype.card A : ℚ) := by
  apply Rat.cast_injective (α := ℝ)
  simp only [Rat.cast_sum,cast_weight,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,row]

variable {α B : Type} {S : Set α} [Fintype S] (lab : S → I)

theorem atom_left (x : α) :
    Support.mass (weight lab) (fun z => z.1.val = x) =
      if x ∈ S then 1 / (Nat.card S : ℚ) else 0 := by
  rw [Support.mass,Fintype.sum_prod_type]
  by_cases h : x ∈ S
  · rw [ite_eq_left h,Finset.sum_eq_single (⟨x,h⟩ : S)]
    · simp only [↓reduceIte,weight_row,Nat.card_eq_fintype_card]
    · intro z _ ne
      have hn : z.val ≠ x := fun e => ne (Subtype.ext e)
      simp only [hn,↓reduceIte,Finset.sum_const_zero]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun z _ => ?_
    have hn : z.val ≠ x := fun e => h (e ▸ z.property)
    simp only [hn,↓reduceIte,Finset.sum_const_zero]

variable (swapBits : B → Equiv.Perm (S × S))
    (fixed : ∀ b z, redraw lab (swapBits b z) = redraw lab z)

include fixed in
theorem atom_swap (b : B) (x : α) :
    Support.mass (weight lab) (fun z => (swapBits b z).1.val = x) =
      if x ∈ S then 1 / (Nat.card S : ℚ) else 0 := by
  rw [← atom_left lab x,Support.mass,Support.mass]
  refine Fintype.sum_equiv (swapBits b) _ _ fun z => ?_
  have hw : weight lab (swapBits b z) = weight lab z := by
    apply Rat.cast_injective (α := ℝ)
    simpa only [cast_weight] using fixed b z
  rw [hw]

def experiment : PreBits S (S × S) B where
  weight := weight lab
  draw z b := (swapBits b z).1.val
  original x := if x ∈ S then 1 / (Nat.card S : ℚ) else 0
  mem z b := (swapBits b z).1.property
  nonneg z := by unfold weight; split <;> positivity
  fixed := atom_swap lab swapBits fixed
  dominated x := by split <;> first | exact le_rfl | positivity

theorem initial_zero (P : α → Prop) :
    (experiment lab swapBits fixed).initialLoss P = 0 := by
  rw [PreBits.initialLoss,ECPoints.Conductor.HaarFinite.prob_eq_expect (Set.toFinite S),
    uniformExpect,tsum_fintype,tsum_fintype,Finset.sum_div,sub_eq_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [experiment,x.property,ite_div]

end ECPoints.Exclusion.Pair

#print axioms ECPoints.Exclusion.Pair.cast_mass
#print axioms ECPoints.Exclusion.Pair.initial_zero
