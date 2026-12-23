import MRField.Release.QAInterpLabel

/-! Precise interpolation of a recorded inertia value. The constant
coefficient is the lower option and the singleton is the signed
change of options. All other coefficients of this model vanish. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace QAInterp
open MRField MRField.Orbit MRChecks.Power MRChecks.Raw MRChecks.Interpolation
open Finset SAV
open scoped Classical

variable {R V ι : Type} [CommRing R] [AddCommGroup V] [Module R V] [DecidableEq ι]
    {π : R} {q n : ℕ}

theorem eval_digits (reg : regular π V) (X Y : Finset ι → V) (H : Finset ι)
    (cost : #H + q ≤ n)
    (same : ∀ S ⊆ H, eval π X S - eval π Y S ∈ multiples π n V) :
    X H - Y H ∈ multiples π q V := by
  let Z := fun I => X I - Y I
  have he (S : Finset ι) : eval π Z S = eval π X S - eval π Y S := by
    simp only [eval,Z,smul_sub,sum_sub_distrib]
  refine diff_digits (eval π Z) ∅ H reg cost ?_
    (diff_of_eval π (eval π Z) ∅ H (by simp) Z (by simp))
  intro S hs
  rw [empty_union,he]
  exact same S hs

variable {α : Type} [DecidableEq α]
    (u v : ι → α) (i : ι) (a : α)

def markModel (π : R) (z : V) (H : Finset ι) :=
  (if H = ∅ then π • (if u i = a then z else 0) else 0) +
    if H = {i} then (if v i = a then z else 0) - (if u i = a then z else 0) else 0

theorem model_eval (π : R) (z : V) (S : Finset ι) :
    eval π (markModel u v i a π z) S =
      π • (if (if i ∈ S then v i else u i) = a then z else 0) := by
  simp only [eval,markModel,smul_add,smul_ite,smul_zero,sum_add_distrib,
    sum_ite_eq',mem_powerset,empty_subset,card_empty,pow_zero,one_smul,↓reduceIte,
    singleton_subset_iff,card_singleton,pow_one]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi,ite_eq_left hi,smul_sub]
    simp only [smul_ite,smul_zero]
    abel
  rw [ite_eq_right hi,ite_eq_right hi,add_zero]

theorem model_high (π : R) (z : V) (H : Finset ι) (ne : H.Nonempty) (other : H ≠ {i}) :
    markModel u v i a π z H = 0 := by simp [markModel,ne.ne_empty,other]

theorem model_mem (z : V) (hz : z ∈ multiples π q V) (H : Finset ι) :
    markModel u v i a π z H ∈ multiples π q V := by
  have hu : (if u i = a then z else 0) ∈ multiples π q V := by split <;> simp [hz]
  have hv : (if v i = a then z else 0) ∈ multiples π q V := by split <;> simp [hz]
  apply Submodule.add_mem
  · split
    · exact Submodule.smul_mem _ _ hu
    exact Submodule.zero_mem _
  split
  · exact Submodule.sub_mem _ hv hu
  exact Submodule.zero_mem _

end QAInterp
#print axioms QAInterp.eval_digits
#print axioms QAInterp.model_eval
#print axioms QAInterp.model_high
#print axioms QAInterp.model_mem
