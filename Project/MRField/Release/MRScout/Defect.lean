import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
One-sided replacement for the local rank comparison. All arithmetic
quantities here are finite-dimensional vector spaces over the residual field.

* P is the primal space, L the sum of the imposed local conditions.
* V is the space of equivariant target valuations at the moving primes.
* D is a space of relaxed dual classes, strict at the fixed places.
* Z collects the fixed obstructions to realizing a valuation in D.

No semisimplicity, perfect pairing, exact global duality or division by a
group order occurs in the calculation.
-/
noncomputable section
set_option autoImplicit false
namespace MRScout.Defect

open Module LinearMap

variable {k P L V D Z : Type*} [Field k]
  [AddCommGroup P] [Module k P] [FiniteDimensional k P]
  [AddCommGroup L] [Module k L] [FiniteDimensional k L]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup D] [Module k D] [FiniteDimensional k D]
  [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]

/-- Realize valuations after killing a bounded-dimensional defect. -/
theorem lift_loss (v : D →ₗ[k] V) (bad : V →ₗ[k] Z)
    (ok : ker bad ≤ range v) :
    finrank k V ≤ finrank k D + finrank k Z := by
  have e := bad.finrank_range_add_finrank_ker
  have h := (Submodule.finrank_mono ok).trans v.finrank_range_le
  have b := Submodule.finrank_le (range bad)
  omega

/-- The only orthogonality required is that global classes pair to zero. -/
theorem orthogonal_loss (loc : P →ₗ[k] L) (pair : D →ₗ[k] Module.Dual k L)
    (orth : ∀ x y, pair y (loc x) = 0) :
    finrank k P + finrank k D ≤
      finrank k (ker pair) + finrank k L + finrank k (ker loc) := by
  have hs : range pair ≤ (range loc).dualAnnihilator := by
    rintro _ ⟨y, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨x, rfl⟩
    exact orth x y
  have hb := Submodule.finrank_mono hs
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (range loc)
  have hl := loc.finrank_range_add_finrank_ker
  have hp := pair.finrank_range_add_finrank_ker
  omega

/-- Numerical input for the dual alternative in MRChecks.RankData.Local.active.
The running score is dim(L) - dim(V). Only the two losses need fixed bounds. -/
theorem rank_data (loc : P →ₗ[k] L) (pair : D →ₗ[k] Module.Dual k L)
    (orth : ∀ x y, pair y (loc x) = 0)
    (v : D →ₗ[k] V) (bad : V →ₗ[k] Z) (ok : ker bad ≤ range v)
    {running C : ℝ}
    (score : (finrank k L : ℝ) - (finrank k V : ℝ) = running)
    (cost : (finrank k (ker loc) : ℝ) + (finrank k Z : ℝ) ≤ C) :
    (finrank k P : ℝ) - (finrank k (ker pair) : ℝ) ≤ running + C := by
  have h₁ := orthogonal_loss loc pair orth
  have h₂ := lift_loss v bad ok
  have h : finrank k P + finrank k V ≤
    finrank k (ker pair) + finrank k L + finrank k (ker loc) + finrank k Z := by omega
  have hr : (finrank k P : ℝ) + finrank k V ≤
    finrank k (ker pair) + (finrank k L : ℝ) + finrank k (ker loc) + finrank k Z := by
    exact_mod_cast h
  linarith only [hr, score, cost]

end MRScout.Defect
