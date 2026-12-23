import MRField.RankOrder

/-! # Prefixes as subsets of the original set of positions -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace MRField.Sampling.Uniform
open Finset Function MRChecks MRChecks.Quotas MRChecks.Histories MRChecks.Balance
open scoped Classical BigOperators
variable {I H J : Type} [Fintype I] [Fintype J] [DecidableEq J] (c : I → J)
  (P : Bounds) (score : H → J → ℝ) (split : J → ℝ) (outside : H → ℝ)
variable {n : ℕ} (t : Fin n ≃ I)

def taken (i : ℕ) : Finset I :=
  univ.filter fun j => (t.symm j).val < i

@[simp] theorem present (i : ℕ) (j : I) : j ∈ taken t i ↔ (t.symm j).val < i := by
  simp [taken]

@[simp] theorem none_taken : taken t 0 = ∅ := by ext; simp

@[simp] theorem all_taken : taken t n = univ := by
  ext j
  exact iff_of_true ((present t n j).mpr (t.symm j).isLt) (mem_univ j)

variable {i : ℕ} (h : i < n)
theorem missing (h : i < n) : t ⟨i,h⟩ ∉ taken t i := by
  rw [present,Equiv.symm_apply_apply]
  exact lt_irrefl _

variable [DecidableEq I]
theorem insert_next (h : i < n) : taken t (i+1) = insert (t ⟨i,h⟩) (taken t i) := by
  ext j
  rw [present,mem_insert,present,Nat.lt_succ_iff,le_iff_eq_or_lt]
  have e : (t.symm j).val = i ↔ j = t ⟨i,h⟩ := by
    rw [← t.symm_apply_eq]
    exact ⟨fun he => Fin.ext he,fun he => congrArg Fin.val he⟩
  rw [e]

omit [DecidableEq J] [Fintype J] in
theorem sum_taken {f : ℕ → J} (he : ∀ u : Fin n, c (t u) = f u.val)
    (g : J → ℝ) (hi : i ≤ n) :
    ∑ j ∈ taken t i, g (c j) = ∑ k ∈ range i, g (f k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [insert_next t hi,sum_insert (missing t hi),sum_range_succ,ih (by omega),he,add_comm]

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.sum_taken
