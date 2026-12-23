import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A weighted squarefree count

The primes can be any set of labels with sizes q. Different labels
may have the same size. We distinguish the local weight from its
multiplicative extension to a finite set.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Euler
open Finset Real
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {X : ℝ}

def val (w : V → ℝ) (s : Finset V) := ∏ v ∈ s, w v
def below (q : V → ℝ) (D : Finset V) (X : ℝ) := D.filter fun v => q v ≤ X
def window (q : V → ℝ) (D : Finset V) (X : ℝ) := D.powerset.filter fun s => val q s ≤ X
def mass (q w : V → ℝ) (D : Finset V) (X : ℝ) := ∑ s ∈ window q D X, val w s
def harmonic (q w : V → ℝ) (D : Finset V) := ∏ v ∈ D, (1 + w v / q v)
def theta (q w : V → ℝ) (D : Finset V) (X : ℝ) :=
  ∑ v ∈ below q D X, w v * log (q v)
def score (q w : V → ℝ) (D : Finset V) (X : ℝ) :=
  ∑ s ∈ window q D X, val w s * log (val q s)

theorem val_insert {s : Finset V} {v : V} (hv : v ∉ s) :
    val w (insert v s) = w v * val w s := prod_insert hv

theorem val_nonneg (hw : ∀ v ∈ D, 0 ≤ w v) : 0 ≤ val w D :=
  prod_nonneg hw

theorem val_one (hq : ∀ v, 1 ≤ q v) (s : Finset V) : 1 ≤ val q s :=
  one_le_prod₀ (fun v _ => hq v)

theorem val_pos (hq : ∀ v, 1 ≤ q v) (s : Finset V) : 0 < val q s :=
  zero_lt_one.trans_le (val_one hq _)

theorem val_mem (hq : ∀ v, 1 ≤ q v) {v : V} (hv : v ∈ D) : q v ≤ val q D := by
  rw [← insert_erase hv,val_insert (notMem_erase _ _)]
  exact le_mul_of_one_le_right (zero_le_one.trans (hq _)) (val_one hq _)

@[simp] theorem mem_window {s : Finset V} :
    s ∈ window q D X ↔ s ⊆ D ∧ val q s ≤ X := by simp [window]

@[simp] theorem mem_below {v : V} :
    v ∈ below q D X ↔ v ∈ D ∧ q v ≤ X := mem_filter

theorem mass_nonneg (hw : ∀ v ∈ D, 0 ≤ w v) (q : V → ℝ) (X : ℝ) :
    0 ≤ mass q w D X :=
  sum_nonneg fun _ hs => val_nonneg (fun v hv => hw v ((mem_window.mp hs).1 hv))

theorem expand (q w : V → ℝ) (D : Finset V) :
    harmonic q w D = ∑ s ∈ D.powerset, val w s / val q s := by
  simp only [harmonic,prod_one_add,val,prod_div_distrib]

theorem pick (D : Finset V) (f : Finset V → V → ℝ) :
    ∑ s ∈ D.powerset, ∑ i ∈ s, f s i =
      ∑ t ∈ D.powerset, ∑ i ∈ D \ t, f (insert i t) i := by
  rw [sum_sigma' (σ := fun _ => V),sum_sigma' (σ := fun _ => V)]
  refine sum_bij' (fun a _ => ⟨a.1.erase a.2,a.2⟩) (fun b _ => ⟨insert b.2 b.1,b.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s,i⟩ h
    simp only [mem_sigma] at h ⊢
    obtain ⟨hs,hi⟩ := h
    exact ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hs)),
      mem_sdiff.mpr ⟨mem_powerset.mp hs hi,notMem_erase _ _⟩⟩
  · rintro ⟨s,i⟩ h
    simp only [mem_sigma] at h ⊢
    obtain ⟨hs,hi⟩ := h
    exact ⟨mem_powerset.mpr (insert_subset (mem_sdiff.mp hi).1
      (mem_powerset.mp hs)),mem_insert_self _ _⟩
  · rintro ⟨s,i⟩ h
    simp [insert_erase (show i ∈ s from (mem_sigma.mp h).2)]
  · rintro ⟨s,i⟩ h
    simp [erase_insert (show i ∉ s from (mem_sdiff.mp (mem_sigma.mp h).2).2)]
  · rintro ⟨s,i⟩ h
    simp [insert_erase (show i ∈ s from (mem_sigma.mp h).2)]

end MRField.Euler
