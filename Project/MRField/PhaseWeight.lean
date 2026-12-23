import MRField.PhaseCube
import MRField.PhaseCoupling

/-!
# The score in the doubled product

It uses all old masks and only the other centered readings.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField.Phase
open Finset Function MRChecks MRChecks.Box
open MRField.Sampling.Uniform MRField.Sites
open scoped BigOperators Classical
variable {I : Type} [DecidableEq I] [Fintype I]
  {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] {M : ℕ}

open Arrays MRChecks.Tags MRChecks.Relabel
variable {x u : Vertex I} {S : Finset (Tag I)}

def flag (P : Prop) : ℝ := if P then 1 else 0

theorem abs_flag (P : Prop) : |flag P| ≤ 1 := by
  unfold flag
  split <;> simp

theorem flag_prod {T : Type} (s : Finset T) (P : T → Prop) :
    (∏ i ∈ s, flag (P i)) = flag (∀ i ∈ s, P i) := by
  by_cases h : ∀ i ∈ s, P i
  · rw [flag,ite_eq_left h]
    exact prod_eq_one fun i hi => by simp [flag,h i hi]
  rw [flag,ite_eq_right h]
  push Not at h
  obtain ⟨i,hi,h⟩ := h
  exact prod_eq_zero hi (by simp [flag,h])

theorem prod_small {T : Type} (s : Finset T) (a : T → ℝ) (h : ∀ t, |a t| ≤ 1) :
    |∏ t ∈ s, a t| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih =>
    rw [prod_insert ht,abs_mul]
    exact (mul_le_mul (h t) ih (abs_nonneg _) zero_le_one).trans (by simp)

variable {p : ℕ} [Fact p.Prime]
namespace Mesh
variable (D : Mesh x u M) (J : Finset I) (A : Matrix X M → Prop)
    (label : Matrix X M → ZMod p) (mask : I → Matrix X M → Prop)

def raw (w : Matrix X M) := flag (A w) * centered 0 (label w)

def score (D : Mesh x u M) (J : Finset I) (A : Matrix X M → Prop)
    (label : Matrix X M → ZMod p) (w : Matrix X M) :=
  (∏ H ∈ J.powerset, flag (A (D.duplicate w H))) *
    ∏ H ∈ J.powerset.erase ∅, centered 0 (label (D.duplicate w H))

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem small (w : Matrix X M) : |D.score J A label w| ≤ 1 := by
  rw [score,abs_mul]
  exact (mul_le_mul (prod_small _ _ (fun _ => abs_flag _))
    (prod_small _ _ (fun _ => bounded _ _)) (abs_nonneg _) zero_le_one).trans (by simp)

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem supports (w : Matrix X M) (h : D.score J A label w ≠ 0) :
    ∀ H ∈ J.powerset, A (D.duplicate w H) := by
  rw [score,flag_prod] at h
  by_contra no
  exact h (by rw [flag,ite_eq_right no,zero_mul])

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem factor (w : Matrix X M) :
    cube (raw A label) (J.toList.map D.pos) w =
      (if label w = 0 then D.score J A label w else 0) - D.score J A label w / p := by
  rw [D.corners _ _ J.nodup_toList,Finset.toList_toFinset]
  simp only [raw,prod_mul_distrib]
  rw [← mul_prod_erase J.powerset (fun H => centered 0 (label (D.duplicate w H)))
    (mem_powerset.mpr (empty_subset _)),D.empty]
  rw [centered,score]
  split <;> ring

end Mesh
end MRField.Phase
#print axioms MRField.Phase.Mesh.factor
