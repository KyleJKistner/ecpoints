import MRField.Rooms

/-!
# Counting the fixed and the freely varying preferred slots
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Primes
open Finset Real Prime.PIT
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {n : ℕ} {S D : Finset (FinPlace K)}

open Euler Ray

namespace Cells
variable {U X : ℝ} {i j : ℕ}
variable {A : Type}

def frozen (t : Key K n A) : Prop := t.isLeft

def fresh (P : A → Prop) (t : Key K n A) : Prop :=
  t.elim (fun _ => False) (fun p => P p.2)

def readout (c : Atom K n → A) (P : A → Prop) (f : K →+* L) : Prop :=
  ∀ a, P (c a) ↔ preferred n f a.1 a.2

variable (c : Atom K n → A) {P : A → Prop} {f : K →+* L} {x : Packet n K}

theorem frozen_count (h : Set.InjOn (tag c U i) (Word.graph x)) (hd : x.1 ⊆ D) :
    (((Word.key (tag c U i) x).filter frozen).card : ℝ) =
      Euler.count (below q D U) x.1 := by
  have e : ∑ t ∈ Word.key (tag c U i) x, (if frozen t then (1:ℝ) else 0) =
      ∑ v ∈ x.1, if q v ≤ U then (1:ℝ) else 0 := by
    rw [Word.key_sum _ h]
    conv_rhs => rw [← sum_coe_sort]
    apply sum_congr rfl
    intro v hv
    simp only [tag,Word.atSite,frozen]
    by_cases he : q v.val ≤ U
    · simp [he,not_lt.mpr he]
    · simp [he,lt_of_not_ge he]
  have eq : x.1.filter (fun v => q v ≤ U) = x.1 ∩ below q D U := by
    ext v
    rw [mem_filter,mem_inter,mem_below]
    exact ⟨fun h => ⟨h.1,hd h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,eq] at e
  exact e

theorem fresh_count (h : Set.InjOn (tag c U i) (Word.graph x)) (hr : readout c P f) :
    number (preferred n f) x ≤
      (((Word.key (tag c U i) x).filter (fresh P)).card : ℝ) +
      (((Word.key (tag c U i) x).filter frozen).card : ℝ) := by
  let F (t : Key K n A) := (if fresh P t then (1:ℝ) else 0) + if frozen t then 1 else 0
  have eq (T : Finset (Key K n A)) :
      ∑ t ∈ T, F t = ((T.filter (fresh P)).card:ℝ) + ((T.filter frozen).card:ℝ) := by
    simp only [F,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [← eq,Word.key_sum _ h,number]
  apply sum_le_sum
  intro v _
  have he : P (c (Word.atSite x v)) ↔ preferred n f v.val (x.2 v) := hr _
  by_cases hu : U < q (Word.atSite x v).fst
  · by_cases hp : preferred n f v.val (x.2 v)
    · simp [F,tag,fresh,frozen,hu,hp,he.mpr hp]
    · simp [F,tag,fresh,frozen,hu,hp,mt he.mp hp]
  · by_cases hp : preferred n f v.val (x.2 v) <;> simp [F,tag,fresh,frozen,hu,hp]

theorem preferred_choice (hr : readout c P f) {a : Atom K n}
    (h : fresh P (tag c U i a)) :
    U < q a.1 ∧ aboveOne f a.1 ∧ orderOf a.2.val.val = n := by
  rw [tag] at h
  split at h
  · rename_i hv
    exact ⟨hv,(hr a).mp h⟩
  · exact False.elim h

end Cells
end Primes
end MRField
#print axioms MRField.Primes.Cells.fresh_count
