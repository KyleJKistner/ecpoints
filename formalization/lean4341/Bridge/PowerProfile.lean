import Bridge.PowerIntrinsicProfile
import Bridge.PowerMarkedPresentation
import Bridge.HaarFiniteRealization

/-!
# The full residual subspace is a function of the retained local profile

The marked probability statement records a local profile and a dimension.
The profile determines even the underlying subgroup in global cohomology.
Its dimension agrees with the residual generator count for any realization
with the specified geometric action.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8200

namespace ECPoints.Conductor.Primitive
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Global.NorthBridge
open ECPoints.Global.RelativeVariety Residues HaarFinite

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)

def fromProfile (a : LocalProfile E p k) :
    Submodule (ZMod p) (Curve.residualH1 E p) :=
  PowerLocal.profileSelmer E p k a.active a.chars

def profileDim (a : LocalProfile E p k) : ℕ :=
  Module.finrank (ZMod p) (fromProfile E p k a)

include odd in
theorem subgroup (χ : GQ →* Multiplicative (ZMod (p.val^(k+1))))
    (lc : IsLocallyConstant χ) :
    fromProfile E p k (profileOf E p k χ) = Higher.tupleSel E p k (decode p k χ) :=
  PowerLocal.profile_selmer E p k χ lc odd

variable {G : Type} [CommGroup G] [Fintype G]
  (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (φ : MarkedExt G)

include hi in
theorem dimension_profile :
    dimension ℓ (family E p k odd ℓ) φ = profileDim E p k (profileOf E p k (ℓ.comp φ.1)) := by
  rw [dimension_eq E p k odd hi,profileDim,subgroup E p k odd _ (marked_lc p k ℓ φ)]
  rfl

include hi odd in
theorem realized_profile (tw : CyclotomicTwistData E p k (ℓ.comp φ.1))
    (h : Realized E p k ℓ φ tw) :
    letI := tw.dualMod
    residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) =
      profileDim E p k (profileOf E p k (ℓ.comp φ.1)) := by
  let := tw.dualMod
  let := (family E p k odd ℓ φ).dualMod
  obtain ⟨e⟩ := realized_same E p k odd ℓ φ tw h
  exact (residualDim_eq p k e).symm.trans (dimension_profile E p k odd hi ℓ φ)

end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.subgroup
#print axioms ECPoints.Conductor.Primitive.dimension_profile
#print axioms ECPoints.Conductor.Primitive.realized_profile
