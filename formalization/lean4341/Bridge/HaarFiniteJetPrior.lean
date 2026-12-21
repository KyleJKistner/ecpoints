import Bridge.HaarFiniteJetOldRing

/-!
# Restriction of the test to the old polynomial quotient

The test uses the ring with exactly the variables from P. Its readout
extends to the full bookkeeping ring when the specified positions and
target are supported on P.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.ReadRing

open Selmer SwitchRing DualNumber TrivSqZeroExt Matrix
open scoped Classical

variable {K Q : Type} [Field K] {e : ℕ} (P : Finset Q)

def Kept (P : Finset Q) (x : Poly K Q e) : Prop :=
  priorInclusion K e P (priorProjection K e P x) = x

theorem kept_scalar (c : K) : Kept P (algebraMap K (Poly K Q e) c) := by
  rw [Kept, AlgHom.commutes, AlgHom.commutes]

theorem kept_zero : Kept P (0 : Poly K Q e) := by rw [Kept, map_zero, map_zero]

theorem Kept.mul {x y : Poly K Q e} (hx : Kept P x) (hy : Kept P y) : Kept P (x * y) := by
  unfold Kept at *
  rw [map_mul, map_mul, hx, hy]

theorem kept_product (T : Finset Q) (ht : T ⊆ P) :
    Kept P (∏ i ∈ T, variableAt K Q e i) := by
  rw [Kept, map_prod, map_prod]
  exact Finset.prod_congr rfl fun i hi => prior_kept K e P i (ht hi)

variable {Γ I d : Type*} [Group Γ] {n : ℕ} [NeZero n]
  {ν : Γ →* Selmer.SwitchRing.Switches I n}
  (J : JetTest K (Poly K Q e) d ν)

def priorTest : JetTest K (Prior K e P) d ν :=
  J.restrictTo (priorProjection K e P) (priorInclusion K e P) (prior_split K e P)

theorem priorTest_hermitian :
    letI := signedStar K Q e
    letI := signedStar K (↥P) e
    J.Zᴴ = J.Z → (priorTest P J).Zᴴ = (priorTest P J).Z := by
  let := signedStar K Q e
  let := signedStar K (↥P) e
  intro h
  apply Matrix.ext
  intro a b
  have hh : star (J.Z b a) = J.Z a b := congrArg (fun M => M a b) h
  change star (priorProjection K e P (J.Z b a)) = priorProjection K e P (J.Z a b)
  rw [← priorProjection_star, hh]

theorem holds_of_prior [Fintype I] [DecidableEq I] {R : Type*} [CommRing R]
    {ρ : R →+* K} {Δ : Matrix d d (GroupRing R (Selmer.SwitchRing.Switches I n))}
    (ht : ∀ i, Kept P (J.t i).fst ∧ Kept P (J.t i).snd)
    (hz : ∀ a b, Kept P (J.Z a b))
    (h : (priorTest P J).Holds ρ Δ) : J.Holds ρ Δ :=
  J.holds_of_restrict (priorProjection K e P) (priorInclusion K e P) (prior_split K e P)
    (fun i => TrivSqZeroExt.ext (ht i).1 (ht i).2) (Matrix.ext hz) h

end ECPoints.Conductor.HaarFinite.ReadRing

#print axioms ECPoints.Conductor.HaarFinite.ReadRing.priorTest
#print axioms ECPoints.Conductor.HaarFinite.ReadRing.priorTest_hermitian
#print axioms ECPoints.Conductor.HaarFinite.ReadRing.holds_of_prior
