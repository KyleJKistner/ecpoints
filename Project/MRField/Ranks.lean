
import MRField.Geometry
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Reading the rank event on scheme points
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace MRField
open SAV Module MRChecks.Points

theorem grows {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ N]
    (f : M →+ N) (inj : Function.Injective f) :
    finrank ℤ M < finrank ℤ N ↔ ∃ y : N, ∀ n : ℕ, 0 < n → n • y ∉ f.range := by
  let S := f.toIntLinearMap.range
  have dims := S.finrank_quotient_add_finrank
  have extdim : finrank ℤ S = finrank ℤ M :=
    LinearMap.finrank_range_of_inj (f := f.toIntLinearMap) inj
  rw [extdim] at dims
  have law (y : N) (n : ℕ) :
      n • S.mkQ y = 0 ↔ n • y ∈ f.range := by
    rw [← map_nsmul]
    exact Submodule.Quotient.mk_eq_zero S
  constructor
  · intro lt
    by_contra! bad
    have zero : finrank ℤ (N ⧸ S) = 0 := by
      apply Module.finrank_eq_zero_iff_isTorsion.mpr
      intro q
      obtain ⟨y,rfl⟩ := S.mkQ_surjective q
      obtain ⟨n,hn,mem⟩ := bad y
      refine ⟨⟨(n:ℤ),mem_nonZeroDivisors_of_ne_zero (by omega)⟩,?_⟩
      change (n:ℤ) • S.mkQ y = 0
      rw [natCast_zsmul]
      exact (law y n).mpr mem
    omega
  · rintro ⟨y,h⟩
    have nz : finrank ℤ (N ⧸ S) ≠ 0 := by
      intro z
      obtain ⟨n,hn⟩ := Module.finrank_eq_zero_iff_isTorsion.mp z (x := S.mkQ y)
      have ht := isOfFinAddOrder_iff_zsmul_eq_zero.mpr
        (show ∃ a : ℤ, a ≠ 0 ∧ a • S.mkQ y = 0 from
          ⟨n.val,nonZeroDivisors.ne_zero n.property,hn⟩)
      obtain ⟨a,ha,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
      exact h a ha ((law y a).mp he)
    omega

variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  {I : Type} (fields : I → Ext k) [∀ i, FiniteDimensional k (fields i)]
  [∀ i, IsGalois k (fields i)] {m : ℕ} (size : ∀ i, finrank k (fields i) ≤ m)

/-- The abstract event is strict growth of the usual Mordell-Weil rank. -/
theorem rank_event (i : I) :
    i ∈ newRank (geometric A fields size) ↔
      finrank ℤ (A.Point k) < finrank ℤ (A.Point (fields i)) := by
  let L := fields i
  let _ : NumberField L := NumberField.of_module_finite k L
  have := Models.finite_generation A L
  let f := A.map (IsScalarTower.toAlgHom k k L)
  have mem (x : A.Point L) : A.map L.val x ∈ basePoints A ↔ x ∈ f.range := by
    have eq (y) : A.map L.val (f y) = A.map (toClosure k k) y := by
      unfold f
      rw [← A.map_comp]
      rfl
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y,A.map_injective L.val ((eq y).trans hy)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y,(eq y).symm⟩
  rw [grows f (A.map_injective _)]
  change (∃ x ∈ ptsAt A L, ∀ n : ℕ, 0 < n → n • x ∉ basePoints A) ↔ _
  constructor
  · rintro ⟨_,⟨y,rfl⟩,hy⟩
    exact ⟨y, fun n hn he => hy n hn ((map_nsmul (A.map L.val) n y) ▸ (mem _).mpr he)⟩
  · rintro ⟨y,hy⟩
    refine ⟨A.map L.val y, ⟨y,rfl⟩, fun n hn => ?_⟩
    rw [← map_nsmul, mem]
    exact hy n hn

end MRField
#print axioms MRField.rank_event
