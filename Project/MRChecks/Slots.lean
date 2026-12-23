import MRChecks.Refinement
import MRChecks.Differences
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Pi

/-!
# Independence of the slots

The tags in a slot specify its nonanchor alternatives, each with its
direction. Distinct slots have distinct sets of tags. Doubling a single
slot and taking its alternating sum produces a vector in the joint span
whose other entries must belong to slots containing *all* those tags.
Eliminate strict supersets first.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.Slots

open Finset Submodule MRChecks.Differences

variable {K V Slot Tag : Type} [Field K] [AddCommGroup V] [Module K V]
  [DecidableEq Tag]

theorem difference_mem {X : Type} [AddCommGroup X] [Module K X]
    (J : Submodule K X) (a x : Tag → Bool) (l : List Tag)
    (f : (Tag → Bool) → X)
    (h : ∀ z ∈ corners a x l, f z ∈ J) :
    delta a l f x ∈ J := by
  induction l generalizing f with
  | nil => exact h x rfl
  | cons i l ih =>
    rw [delta]
    apply ih
    intro y hy
    exact J.sub_mem (h y (.inl hy)) (h _ (.inr ⟨y,hy,rfl⟩))

theorem component (a x : Tag → Bool) (l : List Tag)
    (f : (Tag → Bool) → Slot → V) (j : Slot) :
    delta a l f x j = delta a l (fun y => f y j) x := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [delta,delta,ih]
    rfl

variable (support : Slot → Finset Tag) (U : Slot → Submodule K V)
    (J : Submodule K (Slot → V))

/-- A witness need not initially be supported in just one slot. -/
def leading (j : Slot) : Set V :=
  {v | ∃ y ∈ J, y j = v ∧ ∀ i, ¬ support j ⊆ support i → y i = 0}

theorem extract (j : Slot) (v : V) (f : (Tag → Bool) → Slot → V)
    (joint : ∀ z ∈ corners (fun _ => false) (fun _ => true) (support j).toList, f z ∈ J)
    (ignores : ∀ i t, t ∉ support i → Misses t (fun z => f z i))
    (diagonal : delta (fun _ => false) (support j).toList (fun z => f z j)
      (fun _ => true) = v) :
    v ∈ leading support J j := by
  let a := fun _ : Tag => false
  let x := fun _ : Tag => true
  let l := (support j).toList
  refine ⟨delta a l f x, difference_mem J a x l f joint, ?_, ?_⟩
  · exact (component a x l f j).trans diagonal
  · intro i hi
    obtain ⟨t,ht,hm⟩ := Finset.not_subset.mp hi
    rw [component, annihilate a l _ (show t ∈ l from mem_toList.mpr ht) (ignores i t hm)]
    rfl

variable [Fintype Slot] [DecidableEq Slot]

/-- Elimination on a finite inclusion order. Only the projected upper
bounds and the leading generators are needed. -/
theorem isolate (tags : Function.Injective support)
    (bound : ∀ y ∈ J, ∀ i, y i ∈ U i)
    (gen : ∀ j, U j ≤ span K (leading support J j)) :
    ∀ j, ∀ v ∈ U j, Pi.single j v ∈ J := by
  classical
  let good := fun j => ∀ v ∈ U j, Pi.single j v ∈ J
  let bad := Finset.univ.filter fun j => ¬ good j
  intro t
  by_contra hn
  have hb : bad.Nonempty := ⟨t,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image bad (fun i => (support i).card) hb
  apply (mem_filter.mp hj).2
  let inc : V →ₗ[K] (Slot → V) := LinearMap.single K (fun _ => V) j
  suffices h : U j ≤ J.comap inc from fun v hv => h hv
  refine (gen j).trans (span_le.mpr ?_)
  rintro v ⟨y,hy,hv,hvan⟩
  have other (i : Slot) (hi : i ∈ Finset.univ.erase j) : Pi.single i (y i) ∈ J := by
    have hne : i ≠ j := (mem_erase.mp hi).1
    by_cases h : support j ⊆ support i
    · have big : good i := by
        by_contra ng
        have small := hmax i (mem_filter.mpr ⟨mem_univ _,ng⟩)
        exact hne (tags (Finset.eq_of_subset_of_card_le h small)).symm
      exact big _ (bound _ hy i)
    · simp [hvan _ h]
  have rest : ∑ i ∈ Finset.univ.erase j, Pi.single i (y i) ∈ J := J.sum_mem other
  have reconstruct := Finset.add_sum_erase Finset.univ (fun i => Pi.single i (y i))
    (mem_univ j)
  rw [Finset.univ_sum_single y] at reconstruct
  change Pi.single j v ∈ J
  rw [← hv, eq_sub_of_add_eq reconstruct]
  exact J.sub_mem hy rest

/-- In the limit, freeze a positive joint-span record. Treat each slot
in turn as the variable vertex. This interface says that every generator
on a further refinement occurs on a box of copies of that record. -/
def copies {E : Type} [Preorder E] (base : E) (points : E → Slot → Set V) : Prop :=
  ∀ j, ∃ r ≤ base, ∀ v ∈ points r j, ∃ f : (Tag → Bool) → Slot → V,
    (∀ z ∈ corners (fun _ => false) (fun _ => true) (support j).toList, f z ∈ J) ∧
    (∀ i t, t ∉ support i → Misses t (fun z => f z i)) ∧
    delta (fun _ => false) (support j).toList (fun z => f z j) (fun _ => true) = v

/-- Independence for any fixed family of slots on a stabilized event. -/
theorem independent {E : Type} [Preorder E] (base : E) (points : E → Slot → Set V)
    (stable : ∀ r ≤ base, ∀ j, span K (points r j) = U j)
    (tags : Function.Injective support)
    (bound : ∀ y ∈ J, ∀ i, y i ∈ U i) (copy : copies support J base points)
    (x : Slot → V) :
    x ∈ J ↔ ∀ i, x i ∈ U i := by
  refine ⟨bound x, fun hx => ?_⟩
  have gen (j : Slot) : U j ≤ span K (leading support J j) := by
    obtain ⟨r,hr,hv⟩ := copy j
    rw [← stable r hr j]
    apply span_mono
    intro v h
    obtain ⟨f,joint,skip,diag⟩ := hv v h
    exact extract support J j v f joint skip diag
  rw [← Finset.univ_sum_single x]
  exact J.sum_mem fun i _ => isolate support U J tags bound gen i (x i) (hx i)

end MRChecks.Slots
#print axioms MRChecks.Slots.independent
