import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Simultaneous stabilization over all positive refinements

The index type is finite. The type of events need not be finite. The
preorder should allow adding an arbitrary finite list of auxiliaries.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.Refinement

open Submodule Finset
variable {E I : Type} [Preorder E] [Fintype I]

/-- An event below the current one whose monotone scores cannot drop. -/
theorem stabilize (val : E → I → ℕ) (mono : Monotone val) (base : E) :
    ∃ c ≤ base, ∀ d ≤ c, val d = val c := by
  classical
  let cost (e : E) := ∑ i, val e i
  have nonempty : ∃ n, ∃ c ≤ base, cost c = n := ⟨cost base,base,le_rfl,rfl⟩
  obtain ⟨c,hc,hmin⟩ := Nat.find_spec nonempty
  refine ⟨c,hc,?_⟩
  intro d hd
  have ge : cost c ≤ cost d := by
    rw [hmin]
    exact Nat.find_min' nonempty ⟨d,hd.trans hc,rfl⟩
  funext i
  apply le_antisymm (mono hd i)
  by_contra! lt
  have v : cost d < cost c := Finset.sum_lt_sum (fun j _ => mono hd j)
    ⟨i,mem_univ _,lt⟩
  exact not_lt_of_ge ge v

/-- This also works on arbitrary images in finite quotients of lattices. -/
theorem finite_sets {X : Type} [Finite X] (U : E → I → Set X)
    (mono : Monotone U) (base : E) :
    ∃ c ≤ base, ∀ d ≤ c, U d = U c := by
  let val (e : E) (i : I) := (U e i).ncard
  have hm : Monotone val := fun _ _ h i => Set.ncard_le_ncard (mono h i)
  obtain ⟨c,hc,he⟩ := stabilize val hm base
  refine ⟨c,hc,fun d hd => ?_⟩
  funext i
  exact Set.eq_of_subset_of_ncard_le (mono hd i) (congrFun (he d hd) i).ge

theorem spaces {K X : Type} [Field K] [AddCommGroup X] [Module K X] [Finite X]
    (U : E → I → Submodule K X) (mono : Monotone U) (base : E) :
    ∃ c ≤ base, ∀ d ≤ c, U d = U c := by
  let vals := fun e i => (U e i : Set X)
  have hm : Monotone vals := fun _ _ h i => mono h i
  obtain ⟨c,hc,he⟩ := finite_sets vals hm base
  refine ⟨c,hc,fun d hd => ?_⟩
  funext i
  exact SetLike.coe_injective (congrFun (he d hd) i)

end MRChecks.Refinement
#print axioms MRChecks.Refinement.spaces
