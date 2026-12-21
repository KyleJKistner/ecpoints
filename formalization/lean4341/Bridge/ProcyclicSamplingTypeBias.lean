import Bridge.ProcyclicSamplingGrid
import Bridge.ProcyclicSamplingRegular

/-!
# Weighted normalized means from the type frequencies

One type window per width is enough. The rational prediction on
each row can be compared directly to the real target.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Trials Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

variable {ι C : Type*} {I : Finset ι} {A : Finset C} {kind : ι → C}
    {w : C → ℚ} {T b e : ℝ}

def GoodType (I : Finset ι) (kind : ι → C) (T b e : ℝ) (c : C) :=
  |(multiplicity I kind c : ℝ)/T - b| ≤ e

theorem real_bias (maps : ∀ i ∈ I, kind i ∈ A)
    (pos : ∀ c ∈ A, 0 ≤ w c) (ok : ∀ c ∈ A, GoodType I kind T b e c) :
    |((∑ i ∈ I, w (kind i) : ℚ) : ℝ) / T - b * ((∑ c ∈ A, w c : ℚ) : ℝ)| ≤
      e * ((∑ c ∈ A, w c : ℚ) : ℝ) := by
  rw [grouped maps w]
  push_cast
  rw [div_eq_mul_inv,sum_mul,mul_sum,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun c hc => ?_
  have h : (0:ℝ) ≤ w c := Rat.cast_nonneg.mpr (pos c hc)
  rw [← div_eq_mul_inv,mul_div_right_comm,← sub_mul,abs_mul,abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_right (ok c hc) h

def firstRate (p : ℕ) : ℝ := 1/p
def secondRate (p : ℕ) : ℝ := firstRate p / ((p:ℝ)^2-1)
def selectedRate (p : ℕ) : ℝ := 19*firstRate p/20

theorem rates (p : ℕ) (A : Finset C) (w : C → ℚ) :
    (alpha p A w : ℝ) = firstRate p * ((∑ c ∈ A, w c : ℚ) : ℝ) ∧
    (alpha p A w : ℝ)/((p:ℝ)^2-1) = secondRate p * ((∑ c ∈ A, w c : ℚ) : ℝ) ∧
    19*(alpha p A w : ℝ)/20 = selectedRate p * ((∑ c ∈ A, w c : ℚ) : ℝ) := by
  unfold alpha secondRate selectedRate firstRate
  push_cast
  constructor
  · ring
  constructor <;> ring


structure TypeWindows (p : ℕ) (I J K : Finset ι) (kind : ι → C) (T e : ℝ) (c : C) :
    Prop where
  first : GoodType I kind T (firstRate p) e c
  second : GoodType J kind T (secondRate p) e c
  selected : GoodType K kind T (selectedRate p) e c

theorem type_windows {p : ℕ} {J K : Finset ι} {d : ℝ}
    (maps : ∀ i, kind i ∈ A)
    (pos : ∀ c ∈ A, 0 ≤ w c)
    (ok : ∀ c ∈ A, TypeWindows p I J K kind T d c)
    (small : d * ((∑ c ∈ A, w c : ℚ) : ℝ) ≤ e / 2) :
    Accurate p T (alpha p A w) e (∑ i ∈ I, w (kind i))
      (∑ i ∈ J, w (kind i)) (∑ i ∈ K, w (kind i)) := by
  obtain ⟨a,b,c⟩ := rates p A w
  unfold Accurate near
  rw [b,c,a]
  exact ⟨(real_bias (fun i _ => maps i) pos (fun i hi => (ok i hi).first)).trans small,
    (real_bias (fun i _ => maps i) pos (fun i hi => (ok i hi).second)).trans small,
    (real_bias (fun i _ => maps i) pos (fun i hi => (ok i hi).selected)).trans small⟩

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.real_bias
#print axioms ECPoints.Curve.Sampling.Moments.Counts.rates
#print axioms ECPoints.Curve.Sampling.Moments.Counts.type_windows
