import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.Linarith

/-!
# Conditioning on many Kummer readings

Use unnormalized masses at a type, on a bounded set of Frobenius
observations X times an arbitrary finite abelian group R of readings.
A uniform additive Fourier error gives the same pointwise error. Only
the bounded alphabet size and one group-model denominator enter the
conditional discrepancy estimate. Errors may be compared before any
conditioning on additional events in the history.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Conditioning
open Finset
open scoped BigOperators
variable {R : Type} [AddCommGroup R] [Fintype R]

def transform (d : R → ℝ) (ψ : AddChar R ℂ) := ∑ a, (d a : ℂ) * ψ a

theorem invert (d : R → ℝ) (b : R) :
    ∑ ψ : AddChar R ℂ, transform d ψ * ψ (-b) = (d b : ℂ) * Fintype.card R := by
  classical
  simp only [transform, Finset.sum_mul, mul_assoc, ← AddChar.map_add_eq_mul,← sub_eq_add_neg]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite,sub_eq_zero]
  simp

theorem point (d : R → ℝ) {ε : ℝ} (h : ∀ ψ, ‖transform d ψ‖ ≤ ε) (b : R) :
    |d b| ≤ ε := by
  have bound : ‖∑ ψ : AddChar R ℂ, transform d ψ * ψ (-b)‖ ≤
      ∑ _ψ : AddChar R ℂ, ε := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro ψ _
    rw [norm_mul,ψ.norm_apply,mul_one]
    exact h ψ
  rw [invert,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,
    sum_const,card_univ,AddChar.card_eq,nsmul_eq_mul,mul_comm _ ε] at bound
  exact le_of_mul_le_mul_right bound (by positivity)

variable {X : Type} [Fintype X] (a b : X → ℝ)
def total (u : X → ℝ) := ∑ x, u x

def variation := ∑ x, |a x / total a - b x / total b|

theorem denominator {ε : ℝ} (h : ∀ x, |a x - b x| ≤ ε) :
    |total a - total b| ≤ Fintype.card X * ε := by
  rw [total,total,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s:=univ) (fun x _ => h x)).trans
    (by simp))

theorem normalize {ε : ℝ} (pa : ∀ x, 0 ≤ a x) (h : ∀ x, |a x - b x| ≤ ε)
    (feasible : (Fintype.card X : ℝ) * ε < total b) :
    0 < total a ∧ variation a b ≤ 2 * Fintype.card X * ε / total b := by
  have cost := denominator a b h
  have hb : 0 < total b := (abs_nonneg _).trans_lt (cost.trans_lt feasible)
  have ha : 0 < total a := by linarith only [feasible,(abs_le.mp cost).1]
  refine ⟨ha,(le_div_iff₀ hb).mpr ?_⟩
  let r := fun x => a x / total a
  have norm : ∑ x, r x = 1 := by
    unfold r
    rw [← sum_div]
    exact div_self ha.ne'
  have each (x : X) :
      |a x / total a - b x / total b| * total b ≤ r x * |total a - total b| + ε := by
    have id : (a x / total a - b x / total b) * total b =
        r x * (total b - total a) + (a x - b x) := by
      rw [sub_mul,div_mul_cancel₀ _ hb.ne']
      unfold r
      rw [mul_sub,div_mul_cancel₀ _ ha.ne']
      abel
    rw [← abs_of_pos hb, ← abs_mul, abs_of_pos hb,id]
    refine (abs_add_le _ _).trans (add_le_add ?_ (h x))
    rw [abs_mul,abs_of_nonneg (div_nonneg (pa x) ha.le : 0 ≤ r x),abs_sub_comm]
  unfold variation
  rw [sum_mul]
  apply (sum_le_sum (fun x _ => each x)).trans
  rw [sum_add_distrib,← sum_mul,norm,one_mul,sum_const,card_univ,nsmul_eq_mul]
  linarith

/-- The nonzero ideal denominator is needed only for the recorded
coordinate. There is no lower bound on an event used to choose the test
after the past was exposed. -/
theorem fiber (f g : X → R → ℝ) {ε : ℝ} (pos : ∀ x r, 0 ≤ f x r)
    (cheb : ∀ x ψ, ‖transform (fun r => f x r - g x r) ψ‖ ≤ ε)
    (b : R) (feasible : (Fintype.card X : ℝ) * ε < total (fun x => g x b)) :
    0 < total (fun x => f x b) ∧
      variation (fun x => f x b) (fun x => g x b) ≤
        2 * Fintype.card X * ε / total (fun x => g x b) :=
  normalize _ _ (fun x => pos x b) (fun x => point _ (cheb x) b) feasible

variable {H : Type} [Fintype H] (w : H → ℝ) {Y : H → Type} [∀ h, Fintype (Y h)]

/-- Mixing over all eligible histories with their original weights
costs at most the uniform conditional error, also for different groups. -/
theorem mixture (f g : ∀ h, Y h → ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (pw : ∀ h, 0 ≤ w h) (hw : ∑ h, w h ≤ 1)
    (err : ∀ h, ∑ y, |f h y - g h y| ≤ δ) :
    ∑ s : Sigma Y, |w s.1 * f s.1 s.2 - w s.1 * g s.1 s.2| ≤ δ := by
  rw [Fintype.sum_sigma]
  simp only [← mul_sub,abs_mul,fun h => abs_of_nonneg (pw h),← mul_sum]
  apply (sum_le_sum (s:=univ) fun h _ => mul_le_mul_of_nonneg_left (err h) (pw h)).trans
  rw [← sum_mul]
  exact mul_le_of_le_one_left hd hw


end MRChecks.Conditioning
#print axioms MRChecks.Conditioning.fiber
#print axioms MRChecks.Conditioning.mixture
