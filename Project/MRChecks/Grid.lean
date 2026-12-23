import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Pi

/-!
# The finite linear independence test

After fixing the extra inertia coordinates, a cell and an ordered
partition give a pair of slots. The only combinatorial hypothesis
needed is that this pair recovers both the cell and the partition.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Grid

open Finset Submodule

variable {k V G Cell Part Slot : Type} [Field k] [AddCommGroup V] [Module k V]
variable [Fintype Cell] [Fintype Part]

/-- Moving between the two available parities cannot kill a nonzero term
at both parities. -/
theorem parity (htwo : (2 : k) ≠ 0) (x y : k) (hx : x ≠ 0) :
    x - y ≠ 0 ∨ x + y ≠ 0 := by
  by_cases e : x - y = 0
  · right
    rw [← sub_eq_zero.mp e, ← two_mul]
    exact mul_ne_zero htwo hx
  · exact Or.inl e

theorem extend_vanishing {M : Type} [AddCommGroup M] [Module k M]
    (P : M →ₗ[k] M →ₗ[k] k) (F : G → M)
    (h : ∀ g h, P (F g) (F h) = 0)
    {x y : M} (hx : x ∈ span k (Set.range F)) (hy : y ∈ span k (Set.range F)) :
    P x y = 0 := by
  apply Submodule.span_induction₂ (p := fun u v _ _ => P u v = 0) _ _ _ _ _ _ _ hx hy
  · rintro _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
    exact h g g'
  · intro a _
    simp
  · intro a _
    simp
  · intro u v w _ _ _ e₁ e₂
    simp [e₁, e₂]
  · intro u v w _ _ _ e₁ e₂
    simp [e₁, e₂]
  · intro a u v _ _ e
    simp [e]
  · intro a u v _ _ e
    simp [e]

def weighted (B : V →ₗ[k] V →ₗ[k] k) (w : Cell → k) (l r : Cell → Part → Slot)
    (x y : Slot → V) : k :=
  ∑ c, w c * ∑ j, B (x (l c j)) (y (r c j))

def weightedLin (B : V →ₗ[k] V →ₗ[k] k) (w : Cell → k) (l r : Cell → Part → Slot) :
    (Slot → V) →ₗ[k] (Slot → V) →ₗ[k] k :=
  LinearMap.mk₂ k (weighted B w l r)
    (by intros; simp [weighted, Finset.sum_add_distrib, mul_add])
    (by intros; simp [weighted, Finset.mul_sum, mul_left_comm])
    (by intros; simp [weighted, Finset.sum_add_distrib, mul_add])
    (by intros; simp [weighted, Finset.mul_sum, mul_left_comm])

/-- No nonzero linear functional on the cell coordinates can vanish
on all paired translations. The same subspace is used on both sides
but the choices of group elements are independent. -/
theorem no_annihilator (B : V →ₗ[k] V →ₗ[k] k) (F : G → Slot → V)
    (l r : Cell → Part → Slot)
    (inj : Function.Injective (fun a : Cell × Part => (l a.1 a.2, r a.1 a.2)))
    (detected : ∀ c, ∃ (j : Part) (x y : Slot → V),
      x ∈ span k (Set.range F) ∧ y ∈ span k (Set.range F) ∧
      (∀ i, i ≠ l c j → x i = 0) ∧ (∀ i, i ≠ r c j → y i = 0) ∧
      B (x (l c j)) (y (r c j)) ≠ 0)
    (w : Cell → k) (van : ∀ g h, weighted B w l r (F g) (F h) = 0) :
    w = 0 := by
  classical
  funext c
  obtain ⟨j,x,y,hx,hy,hxl,hyr,hn⟩ := detected c
  have eq : weighted B w l r x y = 0 :=
    extend_vanishing (weightedLin B w l r) F van hx hy
  have z (c' : Cell) (j' : Part) (hne : (c', j') ≠ (c, j)) :
      B (x (l c' j')) (y (r c' j')) = 0 := by
    by_cases hl : l c' j' = l c j
    · have hr : r c' j' ≠ r c j := fun hr => hne (inj (Prod.ext hl hr))
      rw [hyr _ hr, map_zero]
    · simp [hxl _ hl]
  unfold weighted at eq
  rw [sum_eq_single_of_mem c (mem_univ c)] at eq
  · rw [sum_eq_single_of_mem j (mem_univ j)] at eq
    · exact (mul_eq_zero.mp eq).resolve_right hn
    · intro j' _ hj
      exact z c j' (fun e => hj (congrArg Prod.snd e))
  · intro c' _ hc
    rw [sum_eq_zero, mul_zero]
    intro j' _
    exact z c' j' (fun e => hc (congrArg Prod.fst e))

end MRChecks.Grid
#print axioms MRChecks.Grid.no_annihilator
#print axioms MRChecks.Grid.parity
