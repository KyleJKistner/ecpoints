import MRField.Diverge

/-!
# The gain in the Euler product when weights increase

This only needs a positive lower bound for the prime sum of the gain.
It does not require the exact exponent of either Euler product.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Euler
open Finset Real
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {X : ℝ}

variable {a b g : V → ℝ} {A M c : ℝ}

theorem sum_le_product (f : V → ℝ) (hf : ∀ v ∈ D, 0 ≤ f v) :
    ∑ v ∈ D, f v ≤ ∏ v ∈ D, (1 + f v) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert v d h ih =>
    rw [sum_insert h,prod_insert h,add_mul,one_mul,add_comm]
    have hp : ∀ i ∈ d, 0 ≤ f i := fun i hi => hf i (mem_insert_of_mem hi)
    have he : 1 ≤ ∏ i ∈ d, (1 + f i) :=
      one_le_prod₀ fun i hi => le_add_of_nonneg_right (hp i hi)
    exact add_le_add (ih hp) (le_mul_of_one_le_right (hf v (mem_insert_self _ _)) he)

theorem gain (hq : ∀ v, 1 ≤ q v) (ha : ∀ v ∈ D, 0 ≤ a v)
    (hg : ∀ v ∈ D, 0 ≤ g v) (hm : 0 ≤ M) (h : ∀ v ∈ D, a v ≤ M)
    (higher : ∀ v ∈ D, a v + g v ≤ b v) :
    harmonic q a D * (reciprocal q g D / (1+M)) ≤ harmonic q b D := by
  let f := fun v => g v / q v / (1+M)
  have hf (v) (hv : v ∈ D) : 0 ≤ f v :=
    div_nonneg (div_nonneg (hg _ hv) (zero_le_one.trans (hq _))) (by positivity)
  have hw (v) (hv : v ∈ D) : 0 ≤ a v / q v :=
    div_nonneg (ha _ hv) (zero_le_one.trans (hq _))
  have h₁ : 0 ≤ harmonic q a D :=
    prod_nonneg fun v hv => add_nonneg zero_le_one (hw v hv)
  rw [reciprocal,Finset.sum_div]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_product f hf) h₁) ?_
  rw [harmonic,harmonic,← prod_mul_distrib]
  apply prod_le_prod₀
  · exact fun v hv => mul_nonneg (add_nonneg zero_le_one (hw _ hv))
      (add_nonneg zero_le_one (hf _ hv))
  intro v hv
  have h₂ : a v / q v ≤ M := (div_le_self (ha _ hv) (hq v)).trans (h v hv)
  have h₃ : (1 + a v / q v) * f v ≤ g v / q v :=
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl h₂) (hf v hv)).trans_eq
      (mul_div_cancel₀ _ (by positivity : (1:ℝ)+M ≠ 0))
  have h₄ := div_le_div_of_nonneg_right (higher v hv) (zero_le_one.trans (hq v))
  rw [add_div] at h₄
  rw [mul_add,mul_one]
  linarith

theorem ratio (q a b g : V → ℝ) (A : ℝ) (hc : 0 < c) (hm : 0 ≤ M) (x K : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ D : Finset V, Upper q g D A →
      (∀ y, x ≤ y → y ≤ R → c * y ≤ theta q g D y) →
      (∀ v ∈ D, 0 ≤ a v) → (∀ v ∈ D, a v ≤ M) → (∀ v ∈ D, a v + g v ≤ b v) →
      K * harmonic q a D ≤ harmonic q b D := by
  obtain ⟨R,hr,h⟩ := divergent q g A hc x (K * (1+M))
  refine ⟨R,hr,fun D u low ha hub hh => ?_⟩
  have hD : 0 ≤ harmonic q a D := prod_nonneg fun v hv =>
    add_nonneg zero_le_one (div_nonneg (ha _ hv) (u.positive v).le)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity : (0:ℝ) < 1 + M)).mpr
    (h D u low)) hD).trans (gain u.one ha u.nonneg hm hub hh)

end MRField.Euler
#print axioms MRField.Euler.ratio
