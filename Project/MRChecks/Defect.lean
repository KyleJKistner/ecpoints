import MRChecks.Power

/-!
# The missing-corner defect

Apply this pointwise in g,h. X is the coefficient vector of the value at
h after the base action of g, Y comes from gh and Z from g. The hypothesis
is just the evaluated cocycle identity at all proper vertices.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.Defect

open Finset MRChecks.Interpolation MRChecks.Action

variable {ι R M N : Type} [DecidableEq ι] [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def err (π : R) (a : ι → R) (l : List ι)
    (X Y Z : Finset ι → M) (H : Finset ι) :=
  act π a l X H - Y H + Z H

theorem pointwise (π : R) (a : ι → R) (l : List ι)
    (X Y Z : Finset ι → M) (S : Finset ι) :
    eval π (err π a l X Y Z) S =
      factor π a S l • eval π X S - eval π Y S + eval π Z S := by
  unfold err
  rw [Interpolation.linear,eval_act]

/-- A single defect supplies both the π^|D| error in the upper evaluation
and the distinguished-variable correction over the residue field. -/
theorem simultaneous (π : R) (a : ι → R) (l : List ι)
    (red : M →ₗ[R] N) (killed : ∀ n : N, π • n = 0)
    (cancel : ∀ n : ℕ, ∀ x : M, π^n • x = 0 → x = 0)
    (X Y Z : Finset ι → M) (z : ι) (J : Finset ι) (hz : z ∉ l) (hn : z ∉ J)
    (h : ∀ T ⊂ insert z J,
      factor π a T (z::l) • eval π X T - eval π Y T + eval π Z T = 0) :
    ∃ f : M, (factor π a (insert z J) (z::l) • eval π X (insert z J) -
      eval π Y (insert z J) + eval π Z (insert z J) = π ^ (#J+1) • f) ∧
    ∀ H ⊆ J, err 0 a l (part z (red ∘ X)) (part z (red ∘ Y)) (part z (red ∘ Z)) H =
       -(a z • act 0 a l (red ∘ X) H) + (if H = J then red f else 0) := by
  let T := err π a (z::l) X Y Z
  have vanish (S : Finset ι) (hs : S ⊂ insert z J) : eval π T S = 0 := by
    unfold T
    rw [pointwise]
    exact h S hs
  refine ⟨T (insert z J),?_,?_⟩
  · rw [← pointwise]
    simpa only [card_insert_of_notMem hn] using only_top π T _ vanish
  · intro H hH
    have hne := notMem_mono hH hn
    have he : red (T (insert z H)) = if H = J then red (T (insert z J)) else 0 := by
      by_cases eq : H = J
      · simp [eq]
      · have sub : insert z H ⊂ insert z J := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨Finset.insert_subset_insert z hH,fun ht => eq ?_⟩
          simpa only [erase_insert hne,erase_insert hn] using
            congrArg (fun S : Finset ι => S.erase z) ht
        have hv : T (insert z H) = 0 :=
          coeff_zero π cancel _ _ fun _ ht =>
            vanish _ (Finset.ssubset_of_subset_of_ssubset ht sub)
        simp [hv,eq]
    rw [← he]
    unfold T err
    rw [map_add,map_sub,derivative π a l red killed _ z hz _ hne]
    simp only [part,Function.comp_def]
    abel

open MRChecks.Power

/-- Proper equations with one extra digit suffice. On every proper face
the coefficient reduces to zero. At the top vertex the discrepancy between
the differential and π^r times the top defect is zero at level r+1. -/
theorem finite (π : R) (a : ι → R) (l : List ι)
    (red : M →ₗ[R] N) (killed : ∀ n : N, π • n = 0) (reg : regular π M)
    (X Y Z : Finset ι → M) (z : ι) (J : Finset ι) (hz : z ∉ l) (hn : z ∉ J)
    (h : ∀ T ⊂ insert z J,
      factor π a T (z::l) • eval π X T - eval π Y T + eval π Z T ∈
        multiples π (#J+2) M) :
    ∃ f : M, (factor π a (insert z J) (z::l) • eval π X (insert z J) -
      eval π Y (insert z J) + eval π Z (insert z J) - π ^ (#J+1) • f ∈
      multiples π (#J+2) M) ∧
    ∀ H ⊆ J, err 0 a l (part z (red ∘ X)) (part z (red ∘ Y)) (part z (red ∘ Z)) H =
       -(a z • act 0 a l (red ∘ X) H) + (if H = J then red f else 0) := by
  let T := err π a (z::l) X Y Z
  let L := multiples π (#J+2) M
  have vanish (S : Finset ι) (hs : S ⊂ insert z J) : eval π T S ∈ L := by
    unfold T
    rw [pointwise]
    exact h S hs
  refine ⟨T (insert z J),?_,?_⟩
  · rw [← pointwise]
    simpa only [card_insert_of_notMem hn] using proper π L T _ vanish
  · intro H hH
    have hne := notMem_mono hH hn
    have he : red (T (insert z H)) = if H = J then red (T (insert z J)) else 0 := by
      by_cases eq : H = J
      · simp [eq]
      · have sub : insert z H ⊂ insert z J := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨Finset.insert_subset_insert z hH,fun ht => eq ?_⟩
          simpa only [erase_insert hne,erase_insert hn] using
            congrArg (fun S : Finset ι => S.erase z) ht
        have above := proper π L T (insert z H) fun _ ht =>
          vanish _ (Finset.ssubset_of_subset_of_ssubset (Finset.ssubset_iff_subset_ne.mp ht).1 sub)
        have high : π^#(insert z H) • T (insert z H) ∈ L := by
          simpa only [sub_sub_cancel] using L.sub_mem (vanish _ sub) above
        have bd : #(insert z H) + 1 ≤ #J + 2 := by
          rw [card_insert_of_notMem hne]
          have := card_le_card hH
          omega
        obtain ⟨y,hy⟩ := final_digit π reg (weaken π bd high)
        rw [hy,map_smul,pow_one,killed,ite_eq_right eq]
    rw [← he]
    unfold T err
    rw [map_add,map_sub,derivative π a l red killed _ z hz _ hne]
    simp only [part,Function.comp_def]
    abel


end MRChecks.Defect
#print axioms MRChecks.Defect.simultaneous
#print axioms MRChecks.Defect.finite
