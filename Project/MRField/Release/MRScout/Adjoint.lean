import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
Adjoint-stable support for §2. A positive involution on the algebra is
enough. The representation on the point group requires no chosen pairing.
For extension of scalars the adjoint is extended linearly.
-/
noncomputable section
set_option autoImplicit false

namespace MRScout.Adjoint
open Module LinearMap
open scoped TensorProduct

variable {k R V : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]

/-- An anisotropic bilinear form restricts nondegenerately to every subspace.
Keep the second slot free. -/
theorem project (b : R →ₗ[k] Module.Dual k R) (I : Submodule k R)
    [FiniteDimensional k I] (pos : ∀ x, b x x = 0 → x = 0) (z : R) :
    ∃ y ∈ I, ∀ i ∈ I, b i (z-y) = 0 := by
  let p : R →ₗ[k] Module.Dual k I := I.subtype.dualMap.comp b.flip
  let f := p.comp I.subtype
  have hf : Function.Injective f := by
    rw [← ker_eq_bot, Submodule.eq_bot_iff]
    intro i h
    refine Subtype.ext (pos i ?_)
    exact DFunLike.congr_fun (mem_ker.mp h) i
  have h := (injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hf
  obtain ⟨y,hy⟩ := h (p z)
  refine ⟨y,y.property,fun i hi => ?_⟩
  rw [map_sub, sub_eq_zero]
  exact (DFunLike.congr_fun hy ⟨i,hi⟩).symm

/-- Every finite-dimensional two-sided ideal is stable under an anisotropic
adjoint involution. No cyclic trace identity is needed. -/
theorem stable (I : Submodule k R) [FiniteDimensional k I]
    (left : ∀ r x, x ∈ I → r*x ∈ I) (right : ∀ x r, x ∈ I → x*r ∈ I)
    (a : R →ₗ[k] R) (tr : R →ₗ[k] k)
    (inv : ∀ x, a (a x) = x) (anti : ∀ x y, a (x*y) = a y * a x)
    (pos : ∀ x, tr (a x * x) = 0 → x = 0) {x : R} (hx : x ∈ I) : a x ∈ I := by
  let b : R →ₗ[k] Module.Dual k R :=
    { toFun := fun i => tr.comp (LinearMap.mul k R (a i))
      map_add' := fun x y => by
        ext z
        change tr (a (x+y)*z) = tr (a x*z) + tr (a y*z)
        rw [map_add,add_mul,map_add]
      map_smul' := fun r i => by
        ext z
        change tr (a (r • i)*z) = r • tr (a i*z)
        rw [map_smul,smul_mul_assoc,map_smul] }
  obtain ⟨y,hy,ht⟩ := project b I pos (a x)
  let t := a x - y
  have ort (i : R) (hi : i ∈ I) : tr (a i * t) = 0 := ht i hi
  have e : x*t = 0 := by
    apply pos
    have h := ort _ (left (a x) _ (right x t hx))
    rwa [anti, inv, mul_assoc] at h
  have ht0 : t = 0 := by
    apply pos
    change tr (a (a x - y) * t) = 0
    rw [map_sub,inv,sub_mul,e,map_sub,map_zero,ort _ hy,sub_zero]
  exact (sub_eq_zero.mp ht0).symm ▸ hy

/-- Extend an induced map from the image to the ambient vector space. -/
theorem factor (ρ a : R →ₗ[k] V) (h : ker ρ ≤ ker a) :
    ∃ l : V →ₗ[k] V, l.comp ρ = a := by
  let f := ((ker ρ).liftQ a h).comp ρ.quotKerEquivRange.symm.toLinearMap
  obtain ⟨l,hl⟩ := f.exists_extend
  refine ⟨l, LinearMap.ext fun x => ?_⟩
  have e := LinearMap.congr_fun hl (ρ.rangeRestrict x)
  change l (ρ x) = _
  rw [show l (ρ x) = f (ρ.rangeRestrict x) from e]
  change ((ker ρ).liftQ a h) (ρ.quotKerEquivRange.symm ⟨ρ x,_⟩) = a x
  rw [quotKerEquivRange_symm_apply_image]
  rfl

/-- Extension of scalars preserves stability of the annihilator. -/
theorem extend (L : Type*) [Field L] [Algebra k L]
    (ρ : R →ₗ[k] V) (a : R →ₗ[k] R)
    (h : ∀ x, ρ x = 0 → ρ (a x) = 0)
    (x : L ⊗[k] R) (hx : ρ.baseChange L x = 0) :
    ρ.baseChange L (a.baseChange L x) = 0 := by
  obtain ⟨l,hl⟩ := factor ρ (ρ.comp a) (fun z hz => h z hz)
  change (ρ.baseChange L ∘ₗ a.baseChange L) x = 0
  rw [← baseChange_comp, ← hl, baseChange_comp, comp_apply, hx, map_zero]

theorem dual_nonzero (L : Type*) [Field L] [Algebra k L]
    (ρ : R →ₗ[k] V) (a : R →ₗ[k] R)
    (inv : ∀ x, a (a x) = x) (h : ∀ x, ρ x = 0 → ρ (a x) = 0)
    (x : L ⊗[k] R) (hx : ρ.baseChange L x ≠ 0) :
    ρ.baseChange L (a.baseChange L x) ≠ 0 := by
  intro he
  have e := extend L ρ a h _ he
  have hsq : a.comp a = LinearMap.id := LinearMap.ext inv
  change ρ.baseChange L ((a.baseChange L ∘ₗ a.baseChange L) x) = 0 at e
  rw [← baseChange_comp, hsq, baseChange_id, id_apply] at e
  exact hx e

end MRScout.Adjoint
