import Bridge.HaarFiniteSlice
import Bridge.GeometricStability

/-!
# The fixed curve, prime and group with the geometric inputs supplied

Use one projection per proper subgroup with cyclic quotient, at the
actual conductor weight. Each projection has a canonical geometric twist
and the rank comparison only uses its annihilator.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 9000

namespace ECPoints.Conductor.HaarFinite
open Filter Topology Function ECPoints.Statement ECPoints.Curve
open ECPoints.CyclicRank ECPoints.Global.RelativeVariety
open scoped Classical Fin.CommRing

variable {G : Type} [CommGroup G] [Fintype G]

theorem geometric_slice
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (hp : 3 ≤ p.val)
    (hi : (residual E p).IsIrreducible)
    (hGp : IsPGroup p.val G)
    (hSieve : ConductorSieveHyp G)
    (hTight : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
      (_hℓ : Function.Surjective ℓ)
      (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
      (ε : ℝ), 0 < ε → ∃ D : ℕ, ∀ᶠ X : ℝ in atTop,
        uniformProb (MarkedSpace G X) (fun φ =>
          let tw := twist φ
          letI := tw.dualMod
          D < residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)) < ε)
    (hArrays : ∀ (k : ℕ)
      (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))) (_hℓ : Function.Surjective ℓ)
      (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
      (d m : ℕ), ∃ n ≥ m,
        letI := quotientGroup p k d n
        ArrayInput ℓ twist (quotientCodes p k d n))
    (hCpBound : Nonempty (G ≃* Multiplicative (ZMod p.val)) → CyclicBound E p) :
    TheoremSimultaneousStability E p G ∧
    (Nonempty (G ≃* Multiplicative (ZMod p.val)) → TheoremCyclicExpMoments E p) ∧
    TheoremJointHaar E p G := by
  choose k ℓ sur ker using realize_fin p hGp
  let : Fintype (ECPoints.CyclicRank.Kernel G) := Fintype.ofFinite _
  refine theoremIrreducible_slice_of_quotient_arrays E p hp hi hGp hSieve hTight hArrays
    (Finset.univ : Finset (ECPoints.CyclicRank.Kernel G)) k (fun H => projection p (k H) (ℓ H))
    (fun H => projection_onto p _ _ (sur H))
    (fun H => family E p (k H) hp (projection p (k H) (ℓ H))) ?_ hCpBound
  intro φ h
  have hc := CyclicRank.marked_lc φ
  have onto := φ.property.2
  apply (rank_iff_steps (variety E) φ.1 hc onto).mpr
  intro H
  exact relative_step (Fibre p (k H)) E p φ.1 hc onto (ℓ H) (sur H) H (ker H)
    (fibre_nonzero p (k H))
    (geometric_to_primitive E p hp (k H) (ℓ H) φ (h H (Finset.mem_univ _)))

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.geometric_slice
