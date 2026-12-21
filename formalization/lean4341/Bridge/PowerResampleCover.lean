import Bridge.PowerResamplePlan

/-!
# Upper bounds from observed frequencies

The rows may overlap. Only excess atom mass is charged, with no
penalty for model atoms that are not attained. The exceptional
event is measured once in the original sample.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

namespace ECPoints.Resample
open Selmer.Support
open scoped Classical

namespace Cover

variable {B Y : Type*} [Fintype B] [Fintype Y]
  (ν : B → ℚ) (A : Y → B → Prop) (b : Y → ℚ)

def missed (x : B) : Prop := ¬∃ y, A y x

def debit := ∑ y, max (mass ν (A y) - b y) 0

theorem debit_le {e : Y → ℚ} (h : ∀ y, mass ν (A y) ≤ b y + e y)
    (hn : ∀ y, 0 ≤ e y) : debit ν A b ≤ ∑ y, e y :=
  Finset.sum_le_sum fun y _ => max_le (sub_le_iff_le_add'.mpr (h y)) (hn y)

theorem lifted (P : Y → Prop) :
    (∑ x, ∑ y, if A y x ∧ P y then ν x else 0) = mass (fun y => mass ν (A y)) P := by
  rw [Finset.sum_comm,mass]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : P y <;> simp [h,mass]

theorem paid (P : Y → Prop) :
    mass (fun y => mass ν (A y)) P ≤ mass b P + debit ν A b := by
  rw [mass,mass,debit,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs
  · exact sub_le_iff_le_add'.mp (le_max_left _ _)
  · simpa only [zero_add] using le_max_right (mass ν (A y) - b y) 0

theorem by_cover (hn : ∀ x, 0 ≤ ν x) (P R : B → Prop) (Q : Y → Prop)
    (ok : ∀ y x, A y x → P x → ¬R x → Q y) :
    mass ν P ≤ mass b Q + mass ν R + mass ν (missed A) + debit ν A b := by
  have h : mass ν P ≤ mass (fun y => mass ν (A y)) Q + mass ν R + mass ν (missed A) := by
    rw [← lifted,mass,mass,mass,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h0 : 0 ≤ (∑ y, if A y x ∧ Q y then ν x else 0) :=
      Finset.sum_nonneg fun y _ => (by split <;> first | exact hn x | exact le_rfl)
    have hR : 0 ≤ if R x then ν x else 0 := (by split <;> first | exact hn x | exact le_rfl)
    have hm : 0 ≤ if missed A x then ν x else 0 := (by split <;> first | exact hn x | exact le_rfl)
    by_cases hp : P x
    · rw [ite_eq_left hp]
      by_cases hr : R x
      · rw [ite_eq_left hr]
        exact (le_add_of_nonneg_left h0).trans (le_add_of_nonneg_right hm)
      by_cases he : missed A x
      · rw [ite_eq_left he]
        exact le_add_of_nonneg_left (add_nonneg h0 hR)
      obtain ⟨y,hy⟩ := not_not.mp he
      apply le_trans _ (le_add_of_nonneg_right hm)
      apply le_trans _ (le_add_of_nonneg_right hR)
      have ey := ok y x hy hp hr
      exact (ite_eq_left (And.intro hy ey)).symm.le.trans
        (Finset.single_le_sum (f := fun z => if A z x ∧ Q z then ν x else 0)
          (fun _ _ => (by split <;> first | exact hn x | exact le_rfl)) (Finset.mem_univ y))
    · rw [ite_eq_right hp]
      exact add_nonneg (add_nonneg h0 hR) hm
  linarith only [h,paid ν A b Q]

end Cover
end ECPoints.Resample

#print axioms ECPoints.Resample.Cover.by_cover
