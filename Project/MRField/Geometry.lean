
import MRField.Torsion
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.FieldTheory.Normal.Basic

/-!
# A family of actual point groups over a number field
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace MRField
open SAV Module MRChecks.Points

theorem cosets {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [fg : Module.Finite ℤ M] (u : M →+ N) (n : ℕ) (hn : 0 < n) :
    ∃ r : Set N, r.Finite ∧ ∀ x ∈ u.range, ∃ y ∈ u.range, x - n • y ∈ r := by
  have : AddGroup.FG M := Module.Finite.iff_addGroup_fg.mp fg
  let H := (nsmulAddMonoidHom (α := M) n).range
  have : Finite (M ⧸ H) := AddSubgroup.finiteIndex_iff_finite_quotient.mp
    (AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg M hn.ne')
  let q := QuotientAddGroup.mk' H
  obtain ⟨s,hs⟩ := (QuotientAddGroup.mk'_surjective H).hasRightInverse
  refine ⟨Set.range (fun i : M ⧸ H => u (s i)), Set.finite_range _, ?_⟩
  rintro _ ⟨x,rfl⟩
  have hx : x - s (q x) ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp (hs (q x)).symm
  obtain ⟨y,hy⟩ := hx
  change n • y = _ at hy
  exact ⟨u y,⟨y,rfl⟩,q x,by rw [← map_nsmul, hy, map_sub, sub_sub_cancel]⟩

variable {k : Type} [Field k] (A : AbVar k)

theorem inc_base (L : Ext k) : basePoints A ≤ ptsAt A L := by
  rintro _ ⟨x,rfl⟩
  refine ⟨A.map (IsScalarTower.toAlgHom k k L) x,?_⟩
  rw [← A.map_comp]
  rfl

theorem stable (L : Ext k) [Normal k L] (σ : GK k)
    {x : Geom A} (hx : x ∈ ptsAt A L) : A.act σ x ∈ ptsAt A L := by
  obtain ⟨y,rfl⟩ := hx
  refine ⟨A.map (σ.restrictNormal L).toAlgHom y,?_⟩
  rw [← A.map_comp, AbVar.act, ← A.map_comp]
  exact congrArg (fun t => A.map t y) (AlgHom.ext fun z => σ.restrictNormal_commutes L z)

theorem fixed {x : Geom A} {L : Ext k} (hx : x ∈ ptsAt A L)
    (σ : GK k) (hσ : σ ∈ L.fixingSubgroup) : A.act σ x = x := by
  obtain ⟨y,rfl⟩ := hx
  have s : (galHom k σ).comp L.val = L.val :=
    AlgHom.ext (fun z => (L.mem_fixingSubgroup_iff σ).mp hσ z z.property)
  rw [AbVar.act, ← A.map_comp, s]

theorem equal_iff (L : Ext k) :
    ptsAt A L = basePoints A ↔ Function.Surjective (A.map (IsScalarTower.toAlgHom k k L)) := by
  let f := A.map (IsScalarTower.toAlgHom k k L)
  have eq (x) : A.map L.val (f x) = A.map (toClosure k k) x := by
    unfold f
    rw [← A.map_comp]
    rfl
  constructor
  · intro h y
    have hy : A.map L.val y ∈ ptsAt A L := ⟨y,rfl⟩
    rw [h] at hy
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,A.map_injective L.val ((eq x).trans hx)⟩
  · intro h
    refine le_antisymm ?_ (inc_base A L)
    rintro _ ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := h y
    exact ⟨x,(eq x).symm⟩

variable [NumberField k]

theorem finite_division (n : ℕ) (hn : 0 < n) (b : Geom A) :
    {y : Geom A | n • y = b}.Finite := by
  by_cases h : ∃ z : Geom A, n • z = b
  · obtain ⟨z,rfl⟩ := h
    apply ((PowAPI.finite A (AlgebraicClosure k) hn).image (fun t => t+z)).subset
    intro y hy
    exact ⟨y-z,show n • (y-z) = 0 by rw [smul_sub, show n • y = n • z from hy, sub_self],
      sub_add_cancel ..⟩
  · exact Set.finite_empty.subset fun y hy => (h ⟨y,hy⟩).elim

variable {I : Type} (fields : I → Ext k) [∀ i, FiniteDimensional k (fields i)]
  [∀ i, IsGalois k (fields i)] {m : ℕ} (size : ∀ i, finrank k (fields i) ≤ m)

/-- Specialize the point-group hypotheses of the original Lean theorem. -/
def geometric (size : ∀ i, finrank k (fields i) ≤ m) : Family (Geom A) I where
  base := basePoints A
  points i := ptsAt A (fields i)
  inc i := inc_base A (fields i)
  G := GK k
  action := A.act
  stable g i _ h := stable A (fields i) g h
  fixed x := ⟨by rintro ⟨q,rfl⟩ σ; exact A.act_toClosure σ q, A.descent x⟩
  bounded := by
    apply (Bound.torsion_finite A m).subset
    rintro x ⟨⟨i,hx⟩,ht⟩
    exact ⟨⟨fields i,inferInstance,size i,hx⟩,ht⟩
  reps := by
    have := Models.finite_generation A k
    exact cosets (A.map (toClosure k k))
  division := finite_division A

end MRField
#print axioms MRField.geometric
