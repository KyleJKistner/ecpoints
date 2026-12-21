import Bridge.CyclicSAV
import Bridge.ConductorStability

/-!
# Compatibility of cyclic rank tests with the conductor-stability interface

This file uses the analytic branch's definitions. It is a separate
adapter so the rank lemmas have no dependency on the analytic branch.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500

namespace ECPoints.CyclicRank
open Filter Topology Function SAV
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Conductor ECPoints.Curve
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G]
  (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)

theorem marked_lc (φ : MarkedExt G) : IsLocallyConstant φ.val := by
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  exact (IsLocallyConstant.iff_continuous _).mpr φ.property.1

def CyclicRankTests (G : Type) [CommGroup G] [Fintype G] : Prop :=
  ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))), Surjective ℓ →
    Tendsto (fun X : ℝ =>
      uniformProb (MarkedSpace G X) (fun φ =>
        Module.rank ℤ ((variety E).Point (intermediateField φ ℓ.ker)) =
          Module.rank ℤ ((variety E).Point ℚ))) atTop (𝓝 1)

theorem marked_top_rank (hG : IsPGroup p.val G)
    (hS : ∀ X, (MarkedSpace G X).Finite)
    (hne : ∀ᶠ X : ℝ in atTop, (MarkedSpace G X).Nonempty)
    (tests : CyclicRankTests E p G) :
    Tendsto (fun X : ℝ =>
      uniformProb (MarkedSpace G X) (fun φ =>
        Module.rank ℤ ((variety E).Point (fixedField φ)) =
          Module.rank ℤ ((variety E).Point ℚ))) atTop (𝓝 1) := by
  apply top_probability (variety E) p hG (fun φ : MarkedExt G => φ.val)
    marked_lc (fun φ => φ.property.2) (MarkedSpace G) hS hne
  intro k ℓ hℓ
  exact tests k ℓ hℓ

theorem stability_of_tests (hi : (residual E p).IsIrreducible)
    (hG : IsPGroup p.val G) (hSieve : ConductorSieveHyp G)
    (tests : CyclicRankTests E p G) : TheoremSimultaneousStability E p G :=
  theoremSimultaneousStability_of_top_rank_and_sieve E p hi hG SAV.cor10 hSieve
    (marked_top_rank E p hG (markedSpace_finite hSieve.kw) hSieve.nonempty tests)

end ECPoints.CyclicRank

#print axioms ECPoints.CyclicRank.marked_top_rank
#print axioms ECPoints.CyclicRank.stability_of_tests
