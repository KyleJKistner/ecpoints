import Bridge.CyclicDomination
import Bridge.CyclicFirstFamily

/-!
# Identifying the first residual dimension on the marked sample
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8600

namespace ECPoints.CyclicRank
open OAI.NumberTheory.RankCircuits.XL North
open Filter Topology ECPoints.Statement ECPoints.Curve
open Global Global.RelativeVariety Global.RelativeVariety.Residues
open ECPoints.Global.NorthBridge.Signed
open ECPoints.RelativeTwist.Prime
open Conductor Conductor.HaarFinite
open scoped Classical Fin.CommRing ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (odd : 3 ≤ p.val)
  (hi : (residual E p).IsIrreducible)
  (χ : GQ →* Multiplicative (ZMod (p.val^(0+1)))) (hc : IsLocallyConstant χ)

def signedDim : ℕ :=
  Module.finrank (ZMod p) (tupleSel E p ((collapse p).toAddMonoidHom.comp (decode p 0 χ)))

include hi in
theorem canonical_presentation :
    let tw := data E p 0 χ hc odd
    letI := tw.dualMod
    residualDim p 0 (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) = signedDim E p χ ∧
      ∃ Y : SkewHerm p 0 (signedDim E p χ),
        SameIsoClass (R := CycloRing p 0) (skewCoker Y)
          (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) := by
  let D := modelAll E p 0 (decode p 0 χ) (decode_lc p 0 χ hc)
  let X := D.variety.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val
  let : Module (CycloRing p 0) X := D.dualModule (Coef.standard p.val 0) odd
  obtain ⟨Y,sk,red,h⟩ := NorthBridge.First.original_primitive E p odd (decode p 0 χ)
    (decode_lc p 0 χ hc) hi
  let U : SkewHerm p 0 (signedDim E p χ) := ⟨Y,red,sk⟩
  obtain ⟨e⟩ := h D
  exact ⟨residual_presentation p 0 (signedDim E p χ) U (M := X) e,U,⟨e⟩⟩

variable (φ : MarkedExt (Multiplicative (ZMod p.val)))

include hi in
theorem firstDim_eq :
    firstDim E p odd φ = signedDim E p ((firstMap p).toMonoidHom.comp φ.val) :=
  (canonical_presentation E p odd hi _
    (Global.RelativeVariety.marked_lc p 0 (firstMap p).toMonoidHom φ)).1

def SignedMoments : Prop :=
  ∀ v : ℝ, 0 < v → ∃ M : ℝ, ∀ᶠ X : ℝ in atTop,
    uniformExpect (MarkedSpace (Multiplicative (ZMod p.val)) X)
      (fun ψ => Real.exp (v * (signedDim E p ((firstMap p).toMonoidHom.comp ψ.val) : ℝ))) ≤ M

include hi odd in
theorem bound_of_signed (h : SignedMoments E p) : CyclicBound E p := by
  apply cyclic_bound E p odd
  unfold ResidualMoments
  simp_rw [firstDim_eq E p odd hi]
  exact h

include hi in
theorem canonical_conclusions {G : Type} [CommGroup G] [Fintype G]
    (hGp : IsPGroup p.val G) (hSieve : ConductorSieveHyp G)
    (hTight : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))),
      Function.Surjective ℓ → TightAt ℓ (family E p k odd ℓ))
    (hMixed : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))),
      Function.Surjective ℓ → ∀ d m, ∃ n ≥ m, QuotientMixedInput ℓ (family E p k odd ℓ) d n)
    (hCp : Nonempty (G ≃* Multiplicative (ZMod p.val)) → SignedMoments E p) :
    TheoremSimultaneousStability E p G ∧
    (Nonempty (G ≃* Multiplicative (ZMod p.val)) → TheoremCyclicExpMoments E p) ∧
    CanonicalJoint E p odd G :=
  canonical_slice E p odd hi hGp hSieve hTight hMixed
    (fun he => bound_of_signed E p odd hi (hCp he))

end ECPoints.CyclicRank

#print axioms ECPoints.CyclicRank.canonical_presentation
#print axioms ECPoints.CyclicRank.firstDim_eq
#print axioms ECPoints.CyclicRank.canonical_conclusions
