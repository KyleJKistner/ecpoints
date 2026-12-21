import Bridge.CyclicGeometric
import Bridge.TwistModel
import Bridge.RelativeRankAdapter
import Bridge.SkewHermCompact
import Bridge.SkewHermHaar

/-!
# Simultaneous stability from joint Haar and the conductor sieve

Use the primitive tests on the same conductor sample for every cyclic
quotient. The nondegeneracy of Haar, the twists, their decomposition
for rank purposes, and the arithmetic corank theorem are discharged.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 365000
set_option maxRecDepth 9000

namespace ECPoints.CyclicRank
open Filter Topology Function MeasureTheory
open ECPoints.Statement ECPoints.Conductor ECPoints.Curve
open Global.RelativeVariety
open scoped Classical Fin.CommRing

variable {G : Type} [CommGroup G] [Fintype G]
  (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (odd : 3 ≤ p.val)

def GeometricTest (k : ℕ) (ℓ : G →* Multiplicative (Layer p k)) (φ : MarkedExt G) : Prop :=
  let tw := family E p k odd (projection p k ℓ) φ
  letI := tw.dualMod
  ∃ m : ℕ, KilledByPiPow p k m (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)

theorem geometric_to_primitive (k : ℕ) (ℓ : G →* Multiplicative (Layer p k)) (φ : MarkedExt G)
    (h : GeometricTest E p odd k ℓ φ) : PrimitiveTest E p φ.1 k ℓ := by
  let χ := (projection p k ℓ).comp φ.1
  let D := modelAll E p k (Residues.decode p k χ)
    (Residues.decode_lc p k χ (Global.RelativeVariety.marked_lc p k (projection p k ℓ) φ))
  let K := Coef.standard p.val k
  let := D.dualModule K odd
  obtain ⟨m,hm⟩ := h
  exact primitive_of_geometric E p k φ.1 ℓ D K odd (r := m) hm

theorem geometric_tests_of_joint (hSieve : ConductorSieveHyp G)
    (joint : TheoremJointHaar E p G)
    (k : ℕ) (ℓ : G →* Multiplicative (Layer p k)) (hℓ : Surjective ℓ) :
    Tendsto (fun X : ℝ => uniformProb (MarkedSpace G X)
      (GeometricTest E p odd k ℓ)) atTop (𝓝 1) := by
  apply twist_torsion_tendsto_one_of_jointHaar E p hSieve.kw hSieve.nonempty joint k
    (skewHermHaar p k) (skewHermHaar_spec p k) _
    (projection p k ℓ) (projection_onto p k ℓ hℓ) (family E p k odd (projection p k ℓ))
  intro d
  exact measure_exists_killedByPiPow_eq_one p k d odd (skewHermHaar p k d)
    (skewHermHaar_spec p k d).1 (skewHermHaar_spec p k d).2

theorem stability_of_geometric (hi : (residual E p).IsIrreducible)
    (hG : IsPGroup p.val G) (hSieve : ConductorSieveHyp G)
    (tests : ∀ (k : ℕ) (ℓ : G →* Multiplicative (Layer p k)), Surjective ℓ →
      Tendsto (fun X : ℝ => uniformProb (MarkedSpace G X)
        (GeometricTest E p odd k ℓ)) atTop (𝓝 1)) : TheoremSimultaneousStability E p G :=
  theoremSimultaneousStability_of_top_rank_and_sieve E p hi hG SAV.cor10 hSieve
    (primitive_tendsto E p hG (fun φ : MarkedExt G => φ.1)
      CyclicRank.marked_lc (fun φ => φ.property.2) (MarkedSpace G)
      (hSieve.nonempty.mono fun X h => ⟨markedSpace_finite hSieve.kw X,h⟩)
      (GeometricTest E p odd) (fun k ℓ _ => geometric_to_primitive E p odd k ℓ) tests)

include odd in
theorem stability_of_joint (hi : (residual E p).IsIrreducible)
    (hG : IsPGroup p.val G) (hSieve : ConductorSieveHyp G)
    (joint : TheoremJointHaar E p G) : TheoremSimultaneousStability E p G :=
  stability_of_geometric E p odd hi hG hSieve (geometric_tests_of_joint E p odd hSieve joint)

end ECPoints.CyclicRank

#print axioms ECPoints.CyclicRank.stability_of_geometric
#print axioms ECPoints.CyclicRank.stability_of_joint
