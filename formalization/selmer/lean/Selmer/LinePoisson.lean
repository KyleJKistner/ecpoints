import Selmer.Trials

/-!
# Translation of a Poisson count with a retained profile

The likelihood recurrence and a sum of squares give a uniform bound
at every sufficiently large truncation, including the boundary term.
We use events of the clipped count and retain the entire local record.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Line.Poisson
open Finset
open scoped Classical
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- We write the mean as b² with b positive. The series may be truncated
    at any K at least the mean. -/
structure Weights (b : F) where
  w : ℕ → F
  nonneg : ∀ i, 0 ≤ w i
  step : ∀ i : ℕ, ((i : F)+1) * w (i+1) = b^2 * w i
  total : ∀ K, (∑ i ∈ range K, w i) ≤ 1

variable {b : F} (W : Weights b)
namespace Weights
def bit (F : Type*) [Zero F] [One F] (P : Prop) : F := if P then 1 else 0

theorem bit_nonneg (P : Prop) : 0 ≤ bit F P := by
  unfold bit
  split <;> simp

def test (K : ℕ) (A : ℕ → Prop) : F := ∑ i ∈ range K, bit F (A i) * W.w i

def flux (A : ℕ → Prop) (i : ℕ) : F :=
  ((i : F) - b^2 + 2*b*bit F (A i)) * ((i : F) * W.w i)

theorem step_bound (A : ℕ → Prop) (i : ℕ) :
    (2*b^2*b) * (bit F (A i) * W.w i - bit F (A (i+1)) * W.w i) ≤
      2*b^2 * W.w i + (W.flux A i - W.flux A (i+1)) := by
  have h : 0 ≤ ((i - b^2)^2 + b^2 - 2*b*(b^2-i)*bit F (A i)) * W.w i := by
    apply mul_nonneg _ (W.nonneg i)
    unfold bit
    split
    · have eq : (i - b^2)^2 + b^2 - 2*b*(b^2-i)*1 = (i-b^2+b)^2 := by ring
      rw [eq]
      exact sq_nonneg _
    · rw [mul_zero,sub_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold flux
  rw [Nat.cast_add,Nat.cast_one,W.step]
  linarith only [h]


theorem forward {K : ℕ} (pos : 0 < b) (far : b^2 ≤ (K : F)) (A : ℕ → Prop) :
    W.test K A - W.test K (fun i => A (i+1)) ≤ 1/b := by
  have h := sum_le_sum (s := range K) (fun i _ => W.step_bound A i)
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_range_sub'] at h
  have endpt : 0 ≤ W.flux A K :=
    mul_nonneg (add_nonneg (sub_nonneg.mpr far)
      (mul_nonneg (mul_nonneg (by norm_num) pos.le) (bit_nonneg _)))
      (mul_nonneg (Nat.cast_nonneg _) (W.nonneg _))
  have start : W.flux A 0 = 0 := by simp [flux]
  rw [start] at h
  have mult : 0 < 2*b^2 := mul_pos (by norm_num) (pow_pos pos _)
  have max := mul_le_mul_of_nonneg_left (W.total K) mult.le
  rw [le_div_iff₀ pos]
  apply le_of_mul_le_mul_left _ mult
  unfold test
  linarith only [h,max,endpt]

omit [IsStrictOrderedRing F] in
theorem complement (K : ℕ) (A : ℕ → Prop) :
    W.test K (fun i => ¬ A i) = (∑ i ∈ range K, W.w i) - W.test K A := by
  unfold test
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : A i <;> simp [bit,h]

theorem adjacent {K : ℕ} (pos : 0 < b) (far : b^2 ≤ (K : F)) (A : ℕ → Prop) :
    |W.test K A - W.test K (fun i => A (i+1))| ≤ 1/b := by
  refine abs_le.mpr ⟨?_,W.forward pos far A⟩
  have low := W.forward pos far (fun i => ¬ A i)
  rw [W.complement,W.complement K (fun i => A (i+1))] at low
  linarith only [low]


def clipped (K : ℕ) (A : ℕ → Prop) (c : ℤ) : F :=
  W.test K fun i => A ((i : ℤ) + c).toNat

theorem travel {K : ℕ} (pos : 0 < b) (far : b^2 ≤ (K : F))
    (A : ℕ → Prop) (c : ℤ) (n : ℕ) :
    |W.clipped K A c - W.clipped K A (c+n)| ≤ (n : F) * (1/b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (abs_sub_le _ (W.clipped K A (c+n)) _).trans ?_
    rw [show (n.succ : F) = (n : F) + 1 from Nat.cast_succ n,add_mul,one_mul]
    refine add_le_add ih ?_
    have h := W.adjacent pos far (fun j => A ((j : ℤ) + (c+n)).toNat)
    have eq : (fun i : ℕ => A (((i+1 : ℕ) : ℤ) + (c+n)).toNat) =
        (fun i : ℕ => A ((i : ℤ) + (c+(n.succ : ℤ))).toNat) := by
      funext i
      have ee : ((i+1 : ℕ) : ℤ) + (c+n) = (i : ℤ) + (c+(n.succ : ℤ)) := by omega
      rw [ee]
    rw [eq] at h
    exact h

theorem shift {K : ℕ} (pos : 0 < b) (far : b^2 ≤ (K : F))
    (A : ℕ → Prop) (c : ℤ) :
    |W.clipped K A c - W.test K A| ≤ (c.natAbs : F) * (1/b) := by
  have e : W.clipped K A 0 = W.test K A := by simp [clipped]
  rw [← e]
  rcases le_total 0 c with h|h
  · have eq : (0 : ℤ) + c.natAbs = c := by omega
    rw [abs_sub_comm]
    have r := W.travel pos far A 0 c.natAbs
    rw [eq] at r
    exact r
  · have eq : c + (c.natAbs : ℤ) = 0 := by omega
    have r := W.travel pos far A c c.natAbs
    rw [eq] at r
    exact r

end Weights
end Selmer.Line.Poisson
#print axioms Selmer.Line.Poisson.Weights.adjacent
#print axioms Selmer.Line.Poisson.Weights.shift
