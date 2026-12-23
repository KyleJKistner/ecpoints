import MRField.Release.MRScout.Defect

/-!
The valuation lift need not commute with the splitting group. The failure
of equivariance lies in the fixed space of S-unit errors, whose dimension
does not grow with the number of primes. Multiplication by the group order
is never inverted.
-/

noncomputable section
set_option autoImplicit false
namespace MRScout.Valuations
open Module LinearMap

variable {k H : Type*} [Field k] [AddCommGroup H] [Module k H] [FiniteDimensional k H]

/-- For F = Frobenius minus identity, the rank of the allowed valuation
functionals is the dimension of the fixed subspace. -/
theorem dual_kernel (F : H →ₗ[k] H) :
    finrank k (ker F.dualMap) = finrank k (ker F) := by
  have h := F.dualMap.finrank_range_add_finrank_ker
  rw [finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at h
  have g := F.finrank_range_add_finrank_ker
  omega

variable {Γ V X W : Type*} [Fintype Γ]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup X] [Module k X] [FiniteDimensional k X]
  [AddCommGroup W] [Module k W]
  (proj : X →ₗ[k] W) (lift : V →ₗ[k] X) (act : Γ → X →ₗ[k] X)
  (agree : ∀ g v, proj (act g (lift v)) = proj (lift v))

def errors : V →ₗ[k] (Γ → ker proj) :=
  LinearMap.pi (fun g => ((act g).comp lift - lift).codRestrict (ker proj) fun v => by
    change proj (act g (lift v) - lift v) = 0
    rw [map_sub, agree, sub_self])

omit [Fintype Γ] [FiniteDimensional k V] [FiniteDimensional k X] in
theorem good (v : V) : v ∈ ker (errors proj lift act agree) ↔
    ∀ g, act g (lift v) = lift v := by
  rw [mem_ker]
  constructor
  · intro h g
    exact sub_eq_zero.mp (congrArg Subtype.val (congrFun h g))
  · intro h
    funext g
    exact Subtype.ext (sub_eq_zero.mpr (h g))

theorem cost : finrank k V ≤ finrank k (ker (errors proj lift act agree)) +
    Fintype.card Γ * finrank k (ker proj) := by
  let e := errors proj lift act agree
  have h₁ := e.finrank_range_add_finrank_ker
  have h₂ := Submodule.finrank_le (range e)
  rw [Module.finrank_pi_fintype] at h₂
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h₂
  change finrank k V ≤ finrank k (ker e) + _
  omega

end MRScout.Valuations
