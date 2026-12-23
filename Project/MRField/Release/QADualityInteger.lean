import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Integer tests for a finitely generated group

A relation between families of integral linear equations passes to
any torsion-free coefficient group. One only needs the finitely generated
subgroup spanned by the coefficients, even if there are infinitely many
equations. The divisibility tests below take place modulo all torsion.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace QADuality.Integer
open Module

variable {I J M : Type} [Fintype I] [AddCommGroup M]

theorem transfer [Module.IsTorsionFree ℤ M] (f : J → I → ℤ) (w : I → ℤ)
    (step : ∀ c : I → ℤ, (∀ j, ∑ i, f j i • c i = 0) → ∑ i, w i • c i = 0)
    (c : I → M) (h : ∀ j, ∑ i, f j i • c i = 0) : ∑ i, w i • c i = 0 := by
  let L := Submodule.span ℤ (Set.range c)
  have : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ (Set.finite_range c)
  let d (i : I) : L := ⟨c i,Submodule.subset_span (Set.mem_range_self _)⟩
  have coe (v : I → ℤ) : L.subtype (∑ i, v i • d i) = ∑ i, v i • c i := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => map_zsmul _ _ _)
  have hd (j : J) : ∑ i, f j i • d i = 0 :=
    L.subtype_injective ((coe (f j)).trans ((h j).trans (map_zero _).symm))
  rw [← coe]
  suffices e : ∑ i, w i • d i = 0 by rw [e,map_zero]
  by_contra hn
  obtain ⟨g,hg⟩ := Projective.exists_dual_ne_zero ℤ hn
  apply hg
  simp only [map_sum,map_zsmul]
  apply step (fun i => g (d i))
  intro j
  simpa only [map_sum,map_zsmul,map_zero] using congrArg g (hd j)

theorem zero (g : M →+ ℤ) {x : M} (hx : IsOfFinAddOrder x) : g x = 0 := by
  obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp hx
  have h := congrArg g he
  rw [map_zsmul,map_zero,zsmul_eq_mul,Int.cast_id] at h
  exact (mul_eq_zero.mp h).resolve_left hn

variable [Module.Finite ℤ M]

theorem divisible (x : M) (n : ℕ) (h : ∀ f : M →+ ℤ, (n : ℤ) ∣ f x) :
    ∃ y : M, IsOfFinAddOrder (x - n • y) := by
  classical
  let L := Submodule.torsion ℤ M
  let Q := M ⧸ L
  let B := Module.Free.chooseBasis ℤ Q
  let b := B.equivFun
  let a := b.toLinearMap.comp L.mkQ
  have hx (i : Module.Free.ChooseBasisIndex ℤ Q) : (n : ℤ) ∣ a x i :=
    h ((LinearMap.proj i).comp a).toAddMonoidHom
  choose c hc using hx
  obtain ⟨y,hy⟩ := L.mkQ_surjective (b.symm c)
  refine ⟨y,?_⟩
  change x - n • y ∈ AddCommGroup.torsion M
  rw [← Submodule.torsion_int]
  change x - n • y ∈ L
  apply (Submodule.Quotient.mk_eq_zero L).mp
  change L.mkQ (x - n • y) = 0
  rw [map_sub,map_nsmul,hy,sub_eq_zero]
  apply b.injective
  rw [map_nsmul,b.apply_symm_apply]
  funext i
  change a x i = n • c i
  rw [nsmul_eq_mul,hc]

theorem torsion (x : M) (h : ∀ f : M →+ ℤ, f x = 0) : IsOfFinAddOrder x := by
  obtain ⟨y,hy⟩ := divisible x 0 (fun f => by rw [h]; exact dvd_zero _)
  simpa only [zero_smul,sub_zero] using hy

end QADuality.Integer
#print axioms QADuality.Integer.transfer
#print axioms QADuality.Integer.divisible
#print axioms QADuality.Integer.torsion
