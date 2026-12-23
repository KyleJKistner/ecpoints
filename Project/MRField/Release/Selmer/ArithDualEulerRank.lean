import MRField.Release.Selmer.ArithDualComplex
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# The dimension argument at the end of Poitou–Tate

For maps L¹ → C² → H² → L² the kernel of the first arrow is
isotropic. Its rank is therefore at least half the local dimension.
The Euler characteristic bound and an injection C² → (H¹)* force
surjectivity of the last arrow. No perfectness of the top pairing
is needed.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithDual
open Module LinearMap

variable {k U V X Y D : Type*} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup D] [Module k D]

def dualEquiv (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] : V ≃ₗ[k] (V →ₗ[k] k) :=
  let b := Module.finBasis k V
  b.equivFun.trans (b.constr k)

theorem half_range [FiniteDimensional k X]
    (δ : X →ₗ[k] D) (p : X →ₗ[k] X →ₗ[k] k) (hp : Function.Injective p)
    (iso : ∀ x ∈ ker δ, ∀ y ∈ ker δ, p x y = 0) :
    finrank k X ≤ 2 * finrank k (range δ) := by
  let P := ker δ
  let q : P →ₗ[k] (X ⧸ P) →ₗ[k] k :=
    { toFun := fun x => P.liftQ (p x.val) (fun y hy => iso _ x.property y hy)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro z
        obtain ⟨u,rfl⟩ := P.mkQ_surjective z
        exact LinearMap.congr_fun (map_add p x.val y.val) u
      map_smul' := by
        intro r x
        apply LinearMap.ext
        intro z
        obtain ⟨u,rfl⟩ := P.mkQ_surjective z
        exact LinearMap.congr_fun (map_smul p r x.val) u }
  have hq : Function.Injective q := by
    intro x y h
    apply Subtype.ext
    apply hp
    exact LinearMap.ext fun z => LinearMap.congr_fun h (P.mkQ z)
  let e := dualEquiv k (X ⧸ P)
  have hi : Function.Injective (e.symm.toLinearMap ∘ₗ q) := e.symm.injective.comp hq
  have le := LinearMap.finrank_le_finrank_of_injective hi
  change finrank k (ker δ) ≤ finrank k (X ⧸ ker δ) at le
  rw [δ.quotKerEquivRange.finrank_eq] at le
  rw [← δ.finrank_range_add_finrank_ker,two_mul]
  exact Nat.add_le_add_left le _

theorem onto_by_euler [FiniteDimensional k X] [FiniteDimensional k U]
    [FiniteDimensional k V] [FiniteDimensional k Y]
    (δ : X →ₗ[k] D) (π : D →ₗ[k] U) (r : U →ₗ[k] V)
    (p : X →ₗ[k] X →ₗ[k] k) (hp : Function.Injective p)
    (iso : ∀ x ∈ ker δ, ∀ y ∈ ker δ, p x y = 0)
    (chain : range δ ≤ ker π) (lift : ker r ≤ range π)
    (c : D →ₗ[k] Y →ₗ[k] k) (hc : Function.Injective c)
    (euler : 2 * (finrank k Y + finrank k V) ≤ 2 * finrank k U + finrank k X) :
    Function.Surjective r ∧ Function.Surjective c := by
  let e := dualEquiv k Y
  have hi : Function.Injective (e.symm.toLinearMap ∘ₗ c) := e.symm.injective.comp hc
  letI := Module.Finite.of_injective _ hi
  have h₁ := LinearMap.finrank_le_finrank_of_injective hi
  have h₂ := half_range δ p hp iso
  have h₃ := Submodule.finrank_mono chain
  have h₄ := Submodule.finrank_mono lift
  have h₅ := π.finrank_range_add_finrank_ker
  have h₆ := r.finrank_range_add_finrank_ker
  have h₇ := (range r).finrank_le
  constructor
  · apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    omega
  · letI : Module.Finite k (Y →ₗ[k] k) := Module.Finite.equiv e
    have eq : finrank k D = finrank k (Y →ₗ[k] k) := by
      rw [← e.finrank_eq]
      omega
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp hc

end Selmer.ArithDual

#print axioms Selmer.ArithDual.half_range
#print axioms Selmer.ArithDual.onto_by_euler
