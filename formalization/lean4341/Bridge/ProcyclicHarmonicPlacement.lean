import OAI.NumberTheory.RankCircuits.Place.Inertia
import OAI.NumberTheory.RankCircuits.XL.North.Steer
import OAI.NumberTheory.BSD.RADCOM.ST.ChebotProof

/-!
# Arithmetic Frobenius at the fixed p-adic embedding

Compare North's local Frobenius with the finite-field placements used
by the checked logarithmic Chebotarev theorem.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter Finset
open scoped Topology Classical


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North

variable (K : IntermediateField ℚ QB) [NumberField K] [IsGalois ℚ K] (q : Nat.Primes)

def completeMap (q : Nat.Primes) : QL q →+* Cp q :=
  algebraMap (PadicAlgCl q) (PadicComplex q)

theorem complete_norm (x : QL q) : ‖completeMap q x‖ = ‖x‖ :=
  UniformSpace.Completion.norm_coe (x : PadicAlgCl q)

def placement : FinEmb K q :=
  (completeMap q).comp ((via q).comp (algebraMap K QB))

def atPrime : Gal(K/ℚ) := (loc q (frob q)).restrictNormal K

theorem atPrime_spec : IsFrobenius (placement K q) (atPrime K q) := by
  intro x hx
  change ‖completeMap q (via q (algebraMap K QB x))‖ ≤ 1 at hx
  rw [complete_norm] at hx
  have h := (pair_spec q).froben _ hx
  have hr := (loc q (frob q)).restrictNormal_commutes K x
  change ‖completeMap q (via q (algebraMap K QB (atPrime K q x))) -
    completeMap q (via q (algebraMap K QB x)) ^ q.val‖ < 1
  rw [← map_pow,← map_sub,complete_norm,atPrime,hr,via_loc]
  exact h


theorem conjugate_placement (h : Unram K q) (v : FinEmb K q) :
    ∃ σ : Gal(K/ℚ), σ⁻¹ * atPrime K q * σ = frobeniusAt v := by
  let := (placement K q).toAlgebra
  obtain ⟨σ,hσ⟩ := (Normal.algHomEquivAut ℚ (Cp q) K).symm.surjective v.toRatAlgHom
  have hv (x : K) : v x = placement K q (σ x) := DFunLike.congr_fun hσ.symm x
  refine ⟨σ,pad_frob_unique h ?_⟩
  intro x hx
  rw [hv] at hx
  rw [hv,hv,AlgEquiv.mul_apply,AlgEquiv.mul_apply]
  change ‖placement K q (σ (σ.symm (atPrime K q (σ x)))) -
    placement K q (σ x) ^ q.val‖ < 1
  rw [AlgEquiv.apply_symm_apply]
  exact atPrime_spec K q (σ x) hx

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.complete_norm
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.atPrime_spec
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.conjugate_placement

#print axioms OAI.NumberTheory.BSD.RADCOM.logChebot
