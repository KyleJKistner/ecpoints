import Bridge.HaarFiniteJetPriorArray
import Bridge.PrimeColumnMorphism

/-!
# The first component really is zero on a successful prefix

The only terms that can survive are supported entirely on earlier
positions and have degree at most j−1. This makes the old zero test
a consequence of earlier pair identities and residual minimality.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8700
set_option maxErrors 6

namespace ECPoints.Conductor.HaarFinite

open Selmer.SwitchRing Selmer.Difference ReadRing
open DualNumber TrivSqZeroExt
open scoped Classical

variable {p : Nat.Primes} {k d j l : ℕ} {I : Type}
variable {R : Type} [CommRing R]
local notation "N" => p.val ^ (k + 1)
local notation "Γ" => Selmer.SwitchRing.Switches I (N)
local notation "C₀" => PrefixRing p j l

variable (u : (Fin j × Fin l) ↪ I) (P : Finset (Fin j × Fin l)) (q : Fin j × Fin l)

namespace ReadRing

theorem jet_old_zero {K Q : Type} [CommRing K] [DecidableEq Q] [Fintype Q]
    (e : ℕ) (U : Finset Q) (t : Q) (a : Finset Q → K)
    (h : ∀ T, T ⊆ U → T.card ≤ e → a T = 0) :
    (∑ T : Finset Q, jetBase K Q e (a T) * ∏ i ∈ T, jetVariable K e U t i).fst = 0 := by
  rw [fst_sum]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases ht : t ∈ T
  · rw [← Finset.mul_prod_erase _ _ ht, fst_mul, fst_mul, jetVariable, ite_eq_left rfl,
      fst_eps, zero_mul, mul_zero]
  rw [jetVariable_prod e U t ht, oldVariable_prod]
  by_cases hu : T ⊆ U
  · rw [ite_eq_left hu]
    by_cases he : T.card ≤ e
    · rw [h T hu he, map_zero, zero_mul, fst_zero]
    rw [ReadRing.high K Q e T (lt_of_not_ge he), map_zero, mul_zero, fst_zero]
  rw [ite_eq_right hu, map_zero, mul_zero, fst_zero]

end ReadRing

variable [Fintype I] [DecidableEq I]

local notation "κ" => jetBase (ZMod p.val) (Fin j × Fin l) (j - 1)
local notation "θ" => jetVariable (ZMod p.val) (j - 1) P q
variable (ρ : R →+* ZMod p.val)

theorem jetRead_fst_zero (a : GroupRing R (Γ))
    (zero : ∀ T, T ⊆ P → T.card ≤ j - 1 →
      squareCoeff (fun g => ρ (coeff a g)) (fun g i h => switchPowers g (u (i,h))) T = 0) :
    (jetRead k ρ u P q a).fst = 0 := by
  rw [jetRead_apply]
  let c := fun g : Γ => ρ (coeff a g)
  let n := fun (g : Γ) (i : Fin j) (h : Fin l) => switchPowers g (u (i, h))
  have he := square_expansion (R := DualNumber (C₀)) (fun g => (κ) (c g)) n (θ)
    (fun i => jetVariable_sq _ _ _ i)
  refine Eq.trans ?_ (ReadRing.jet_old_zero (j-1) P q (squareCoeff c n) zero)
  apply congrArg TrivSqZeroExt.fst
  refine he.trans (Finset.sum_congr rfl fun T _ => ?_)
  exact congrArg (· * ∏ i ∈ T, (θ) i)
    (map_squareCoeff (S := DualNumber (C₀)) (κ) c n T).symm

end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.ReadRing.jet_old_zero
#print axioms ECPoints.Conductor.HaarFinite.jetRead_fst_zero
