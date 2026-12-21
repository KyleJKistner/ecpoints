import Selmer.ArithDualEuler
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Compact rank comparison with nonzero fixed vectors

This strengthens the archive's ArithDual.onto_by_euler where nonzero
invariants obstruct surjectivity. The two inclusions already proved
by the archive suffice. Under equality, they become equalities of
subspaces as a conclusion. No exactness hypothesis on the compact
sequence in either position is added.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ECPoints.Global.CompactRank
open Selmer.ArithDual LinearMap Module Function

variable {k U V X Y D : Type*} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup D] [Module k D]

/-- When the independent equations have the expected dimension, they
are all the equations cutting out the localization image. -/
theorem annihilator [FiniteDimensional k V] (r : U →ₗ[k] V)
    (F : X →ₗ[k] V →ₗ[k] k) (inj : Injective F) (h : ∀ x y, F x (r y) = 0)
    : finrank k X + finrank k (LinearMap.range r) ≤ finrank k V ∧
    (finrank k X + finrank k (LinearMap.range r) = finrank k V →
      ∀ v, v ∈ LinearMap.range r ↔ ∀ x, F x v = 0) := by
  let q : X →ₗ[k] (V ⧸ LinearMap.range r) →ₗ[k] k :=
    { toFun := fun x => (LinearMap.range r).liftQ (F x) (by
        rintro _ ⟨y,rfl⟩
        exact h x y)
      map_add' := fun x y => LinearMap.ext fun t => by
        obtain ⟨a,rfl⟩ := (LinearMap.range r).mkQ_surjective t
        exact LinearMap.congr_fun (map_add F x y) a
      map_smul' := fun a x => LinearMap.ext fun t => by
        obtain ⟨b,rfl⟩ := (LinearMap.range r).mkQ_surjective t
        exact LinearMap.congr_fun (map_smul F a x) b }
  have hq : Injective q := by
    intro x y e
    exact inj (LinearMap.ext fun z => LinearMap.congr_fun e ((LinearMap.range r).mkQ z))
  let e := dualEquiv k (V ⧸ LinearMap.range r)
  let : Module.Finite k ((V ⧸ LinearMap.range r) →ₗ[k] k) := Module.Finite.equiv e
  let := Module.Finite.of_injective _ hq
  have le := LinearMap.finrank_le_finrank_of_injective hq
  rw [← e.finrank_eq] at le
  refine ⟨(Nat.add_le_add_right le _).trans_eq
    (LinearMap.range r).finrank_quotient_add_finrank,fun he v => ?_⟩
  have de : finrank k X = finrank k ((V ⧸ LinearMap.range r) →ₗ[k] k) := by
    rw [← e.finrank_eq]
    have := (LinearMap.range r).finrank_quotient_add_finrank
    omega
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank de).mp hq
  constructor
  · rintro ⟨y,rfl⟩ x
    exact h x y
  intro kill
  rw [← Submodule.Quotient.mk_eq_zero]
  by_contra hn
  obtain ⟨f,hf⟩ := Projective.exists_dual_ne_zero k hn
  obtain ⟨x,rfl⟩ := onto f
  exact hf (kill x)

variable [FiniteDimensional k U]
  [FiniteDimensional k X] [FiniteDimensional k Y]

/-- X = local H¹, D = compact H², U = global H², V = local H²,
Y = global H¹. The integer z counts the independent scalar equations.
The last hypothesis in the implication is only an upper bound. -/
theorem squeeze (δ : X →ₗ[k] D) (π : D →ₗ[k] U) (r : U →ₗ[k] V)
    (p : X →ₗ[k] X →ₗ[k] k) (hp : Injective p)
    (iso : ∀ x ∈ ker δ, ∀ y ∈ ker δ, p x y = 0)
    (chain : LinearMap.range δ ≤ ker π) (lift : ker r ≤ LinearMap.range π)
    (c : D →ₗ[k] Y →ₗ[k] k) (hc : Injective c)
    (z : ℕ) (obstruction : z + finrank k (LinearMap.range r) ≤ finrank k V) :
    2 * (finrank k U + z) + finrank k X ≤ 2 * (finrank k Y + finrank k V) ∧
    (2 * (finrank k Y + finrank k V) ≤ 2 * (finrank k U + z) + finrank k X →
      z + finrank k (LinearMap.range r) = finrank k V ∧
      2 * finrank k (ker δ) = finrank k X ∧
      LinearMap.range δ = ker π ∧ ker r = LinearMap.range π ∧ Bijective c) := by
  let e := dualEquiv k Y
  have hi : Injective (e.symm.toLinearMap.comp c) := e.symm.injective.comp hc
  let := Module.Finite.of_injective _ hi
  have h₁ := LinearMap.finrank_le_finrank_of_injective hi
  have h₂ := half_range δ p hp iso
  have h₃ := Submodule.finrank_mono chain
  have h₄ := Submodule.finrank_mono lift
  have h₅ := π.finrank_range_add_finrank_ker
  have h₆ := r.finrank_range_add_finrank_ker
  have h₇ := δ.finrank_range_add_finrank_ker
  refine ⟨by omega, fun bound => ⟨by omega, by omega,
    Submodule.eq_of_le_of_finrank_eq chain (by omega),
    Submodule.eq_of_le_of_finrank_eq lift (by omega),hc,?_⟩⟩
  let : Module.Finite k (Y →ₗ[k] k) := Module.Finite.equiv e
  have eq : finrank k D = finrank k (Y →ₗ[k] k) := by
    rw [← e.finrank_eq]
    omega
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp hc

end ECPoints.Global.CompactRank

#print axioms ECPoints.Global.CompactRank.squeeze
#print axioms ECPoints.Global.CompactRank.annihilator
