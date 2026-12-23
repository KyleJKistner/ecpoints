import MRChecks.Sizes
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

/-!
# The layer calculation on the original lattice

After removing a unit, the single upper-right entry on an effective
unipotent is t^n on the truncated expansion of length s. For general
invariant factors the total length bounds the truncated kernel. The
last result is a deterministic bound for all layers at once.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Layers
open Finset
variable {p s : ℕ}

abbrev Digits (p s : ℕ) := Fin s → ZMod p

def shifted (n : ℕ) (x : Digits p s) (i : Fin s) : ZMod p :=
  if h : n ≤ i.val then x ⟨i.val - n,by omega⟩ else 0

theorem zero (n : ℕ) (x : Digits p s) :
    shifted n x = 0 ↔ ∀ i : Fin s, i.val < s-n → x i = 0 := by
  constructor
  · intro h i hi
    have v := congrFun h (⟨i.val+n,by omega⟩ : Fin s)
    simpa [shifted] using v
  · intro h
    funext i
    unfold shifted
    split
    · exact h _ (by dsimp; omega)
    · rfl

def kernel (p s n : ℕ) := {v : Digits p s × Digits p s // shifted n v.2 = 0}

def digits (p s n : ℕ) : kernel p s n ≃ Digits p s × Digits p (min n s) where
  toFun v := (v.val.1,fun i => v.val.2 ⟨s-n+i.val,by omega⟩)
  invFun w := ⟨(w.1,fun i => if h : s-n ≤ i.val then w.2 ⟨i.val-(s-n),by omega⟩ else 0),
    (zero n _).mpr fun i hi => by simp [not_le.mpr hi]⟩
  left_inv := by
    rintro ⟨⟨x,y⟩,h⟩
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext i
    dsimp only
    split
    · congr 1
      exact Fin.ext (by dsimp; omega)
    · exact ((zero n y).mp h i (by omega)).symm
  right_inv := by
    rintro ⟨x,y⟩
    refine Prod.ext rfl ?_
    funext i
    dsimp only
    rw [dite_eq_left (Nat.le_add_right _ _)]
    congr 1
    exact Fin.ext (by dsimp; omega)

theorem count (p s n : ℕ) : Nat.card (kernel p s n) = p ^ (s + min n s) := by
  rw [Nat.card_congr (digits p s n),Nat.card_prod,pow_add]
  simp [Digits,Nat.card_fun,Nat.card_zmod]

/-- In the ineffective case, s exceeds the determinant valuation 2t.
Every choice of invariant factors gives the same truncated kernel. -/
theorem low (a b t s : ℕ) (sum : a+b=2*t) (small : 2*t < s) :
    min a s + min b s = 2*t := by omega

variable {I : Type} [Fintype I] (v : I → ℕ)

def forecast (n : ℕ) := ∑ i, min n (v i)
def predicted (n : ℕ) := #(univ.filter fun i => n+1 ≤ v i)
def gap (a b : ℕ) := a-b + (b-a)

theorem diff (n : ℕ) : forecast v (n+1) = forecast v n + predicted v n := by
  unfold forecast predicted
  rw [card_filter,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split <;> omega

theorem support (d : ℕ) (top : ∀ i, v i ≤ d) (n : ℕ) (h : d ≤ n) :
    predicted v n = 0 := by
  unfold predicted
  rw [card_eq_zero,filter_eq_empty_iff]
  intro i _
  have := top i
  omega

/-- Take x n equal to the length killed by the n-th power, and
a n the dimension of layer n+1. The bound is independent of the
number and lengths of the later layers. -/
theorem profile (d R S : ℕ) (x a : ℕ → ℕ)
    (top : ∀ i, v i ≤ d)
    (cum : ∀ n, x (n+1) = x n + a n)
    (control : ∀ n ≤ d, gap (x n) (forecast v n) ≤ R)
    (tail : ∀ r, ∑ n ∈ Ico d r, a n ≤ S)
    (r : ℕ) : ∑ n ∈ range r, gap (a n) (predicted v n) ≤ d * (2*R) + S := by
  let cost := fun n => gap (a n) (predicted v n)
  have first : ∑ n ∈ range d, cost n ≤ d * (2*R) := by
    calc
      _ ≤ ∑ _n ∈ range d, 2*R := by
        apply sum_le_sum
        intro n hn
        have he := mem_range.mp hn
        have left := control n he.le
        have right := control (n+1) he
        rw [cum,diff] at right
        unfold cost
        unfold gap at *
        omega
      _ = _ := by simp
  have last : ∑ n ∈ Ico d r, cost n ≤ S := by
    apply le_trans _ (tail r)
    apply sum_le_sum
    intro n hn
    simp [cost,support v d top n (mem_Ico.mp hn).1,gap]
  rcases le_total r d with h|h
  · exact (sum_le_sum_of_subset_of_nonneg (range_mono h)
      (fun _ _ _ => Nat.zero_le _)).trans (first.trans (Nat.le_add_right _ _))
  · rw [← sum_range_add_sum_Ico cost h]
    exact Nat.add_le_add first last

end MRChecks.Layers
#print axioms MRChecks.Layers.count
#print axioms MRChecks.Layers.profile
