import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel

/-!
# Evaluation on the vertices t_i = 0 or π

Coefficients are indexed by square-free monomials. The module M may
consist of cochains. A submodule L may impose a fixed local condition
on the active face. The defect of the formal upper value then has a
positive sign and one fewer factor of π.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.Interpolation

open Finset

variable {ι R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def eval (π : R) (X : Finset ι → M) (S : Finset ι) :=
  ∑ H ∈ S.powerset, π ^ #H • X H

theorem congr (π : R) {X Y : Finset ι → M} {S : Finset ι}
    (h : ∀ H ⊆ S, X H = Y H) : eval π X S = eval π Y S := by
  exact sum_congr rfl fun _ hh => by rw [h _ (mem_powerset.mp hh)]

theorem linear (π : R) (X Y Z : Finset ι → M) (S : Finset ι) :
    eval π (fun H => X H - Y H + Z H) S = eval π X S - eval π Y S + eval π Z S := by
  simp only [eval,smul_add,smul_sub,sum_add_distrib,sum_sub_distrib]

theorem apply_map (π : R) (A : M →ₗ[R] M) (X : Finset ι → M) (S : Finset ι) :
    eval π (fun H => A (X H)) S = A (eval π X S) := by
  simp only [eval,map_sum,map_smul]

/-- The lower coefficients contribute an element of the fixed local
submodule, whether or not that submodule is saturated. -/
theorem proper (π : R) (L : Submodule R M) (X : Finset ι → M) (S : Finset ι)
    (h : ∀ T ⊂ S, eval π X T ∈ L) :
    eval π X S - π ^ #S • X S ∈ L := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    unfold eval
    rw [← Finset.sum_erase_eq_sub (mem_powerset.mpr (Finset.Subset.refl S))]
    apply L.sum_mem
    intro T ht
    obtain ⟨ne,mem⟩ := mem_erase.mp ht
    have sub := Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp mem,ne⟩
    have step := ih T sub fun U hu =>
      h U (Finset.ssubset_of_subset_of_ssubset (Finset.ssubset_iff_subset_ne.mp hu).1 sub)
    simpa only [sub_sub_cancel] using L.sub_mem (h T sub) step

theorem only_top (π : R) (X : Finset ι → M) (S : Finset ι)
    (h : ∀ T ⊂ S, eval π X T = 0) :
    eval π X S = π ^ #S • X S := by
  apply sub_eq_zero.mp
  simpa using (proper π (⊥ : Submodule R M) X S (fun _ hh => by simp [h _ hh]))

theorem coeff_zero (π : R) (cancel : ∀ n : ℕ, ∀ x : M, π^n • x = 0 → x = 0)
    (X : Finset ι → M) (S : Finset ι) (h : ∀ T ⊆ S, eval π X T = 0) : X S = 0 := by
  exact cancel #S _ ((only_top π X S fun _ ht =>
    h _ (Finset.ssubset_iff_subset_ne.mp ht).1).symm.trans (h _ (Finset.Subset.refl _)))

variable [DecidableEq ι]

def active (π : R) (i : ι) (X : Finset ι → M) (H : Finset ι) :=
  X H + π • X (insert i H)

theorem face (π : R) (X : Finset ι → M) (i : ι) (S : Finset ι) (hi : i ∉ S) :
    eval π X (insert i S) = eval π (active π i X) S := by
  unfold eval
  rw [sum_powerset_insert hi,← sum_add_distrib]
  apply sum_congr rfl
  intro H hH
  have hn : i ∉ H := notMem_mono (mem_powerset.mp hH) hi
  rw [card_insert_of_notMem hn, pow_succ, mul_smul, active, smul_add]

/-- The missing active prime contributes π^|S| X_S, for a box of size
|S| + 1. The top *coefficient* is zero by the formal completion rule. -/
theorem active_error (π : R) (L : Submodule R M) (X : Finset ι → M)
    (i : ι) (S : Finset ι) (hi : i ∉ S) (top : X (insert i S) = 0)
    (h : ∀ T ⊂ S, eval π X (insert i T) ∈ L) :
    eval π X (insert i S) - π ^ #S • X S ∈ L := by
  have hold : ∀ T ⊂ S, eval π (active π i X) T ∈ L := by
    intro T ht
    rw [← face π X i T (notMem_mono (Finset.ssubset_iff_subset_ne.mp ht).1 hi)]
    exact h T ht
  have q := proper π L (active π i X) S hold
  rw [face π X i S hi]
  simpa only [active,top,smul_zero,add_zero] using q

end MRChecks.Interpolation
#print axioms MRChecks.Interpolation.active_error
