import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel

/-!
The cubic transfer argument over any field with 3 = 0, in particular over 𝔽₃.
The action relations and the vanishing of joint invariants are pointwise.
Only the last theorem needs finite dimensionality.
-/

namespace CubicTransfer

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The fixed subspace of a linear automorphism. -/
def fixed (g : V ≃ₗ[K] V) : Submodule K V :=
  LinearMap.ker (g.toLinearMap - LinearMap.id)

theorem mem_fixed {g : V ≃ₗ[K] V} {x : V} : x ∈ fixed g ↔ g x = x := by
  change g x - x = 0 ↔ g x = x
  exact sub_eq_zero

structure Relations (σ τ : V ≃ₗ[K] V) : Prop where
  cubic : ∀ x, σ (σ (σ x)) = x
  invol : ∀ x, τ (τ x) = x
  conjugate : ∀ x, τ (σ (τ x)) = σ.symm x
  joint : ∀ x, σ x = x → τ x = x → x = 0

variable {σ τ : V ≃ₗ[K] V}

/-- The orbit sum of a τ-fixed vector is fixed by both generators. -/
theorem orbit_sum_zero (h : Relations σ τ) {x : V} (hx : τ x = x) :
    x + σ x + σ.symm x = 0 := by
  have hs : σ (σ x) = σ.symm x := σ.eq_symm_apply.mpr (h.cubic x)
  have ht : τ (σ x) = σ.symm x := by
    simpa only [hx] using h.conjugate x
  have ht' : τ (σ.symm x) = σ x := by rw [← ht, h.invol]
  apply h.joint
  · rw [map_add, map_add, hs, σ.apply_symm_apply]
    abel
  · rw [map_add, map_add, hx, ht, ht']
    abel

/-- In characteristic three, the difference σ − σ⁻¹ lands in the σ-fixed space. -/
theorem difference_fixed (h : Relations σ τ) (h3 : (3 : K) = 0)
    {x : V} (hx : τ x = x) : σ (σ x - σ.symm x) = σ x - σ.symm x := by
  have hs : σ (σ x) = σ.symm x := σ.eq_symm_apply.mpr (h.cubic x)
  have hz : (3 : ℕ) • σ.symm x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat, h3, zero_smul]
  rw [map_sub, hs, σ.apply_symm_apply]
  apply sub_eq_zero.mp
  calc
    _ = (3 : ℕ) • σ.symm x - (x + σ x + σ.symm x) := by
      rw [three_nsmul]
      abel
    _ = 0 := by rw [hz, orbit_sum_zero h hx, sub_zero]

/-- The restricted operator N = σ − σ⁻¹. -/
def N (h : Relations σ τ) (h3 : (3 : K) = 0) : fixed τ →ₗ[K] fixed σ :=
  ((σ.toLinearMap - σ.symm.toLinearMap).domRestrict (fixed τ)).codRestrict
    (fixed σ) (fun x => mem_fixed.mpr (difference_fixed h h3 (mem_fixed.mp x.property)))

theorem N_apply (h : Relations σ τ) (h3 : (3 : K) = 0) (x : fixed τ) :
    (N h h3 x : V) = σ x - σ.symm x := rfl

theorem N_injective (h : Relations σ τ) (h3 : (3 : K) = 0) :
    Function.Injective (N h h3) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hzero : σ x - σ.symm x = 0 := congrArg Subtype.val hx
  have heq : σ x = σ (σ x) :=
    (sub_eq_zero.mp hzero).trans (σ.eq_symm_apply.mpr (h.cubic x)).symm
  exact Subtype.ext (h.joint x (σ.injective heq).symm (mem_fixed.mp x.property))

theorem finrank_bound [FiniteDimensional K V] (h : Relations σ τ) (h3 : (3 : K) = 0) :
    Module.finrank K (fixed τ) ≤ Module.finrank K (fixed σ) :=
  LinearMap.finrank_le_finrank_of_injective (N_injective h h3)

#print axioms orbit_sum_zero
#print axioms difference_fixed
#print axioms N_apply
#print axioms N_injective
#print axioms finrank_bound

end CubicTransfer
