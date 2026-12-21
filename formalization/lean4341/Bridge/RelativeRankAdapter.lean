import Bridge.TopRankAdapter
import Bridge.CyclicCertificate

/-!
# Primitive relative tests on the original conductor space

This adapter uses the analytic branch for the marked conductor space
and its sieve hypothesis. It does not replace the marked sample by a
uniform distribution on cyclic subfields.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500

namespace ECPoints.CyclicRank
open Filter Topology Function SAV
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Conductor ECPoints.Curve
open scoped Classical Fin.CommRing

variable {G : Type} [CommGroup G] [Fintype G]
  (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)

def PrimitiveTests (G : Type) [CommGroup G] [Fintype G] : Prop :=
  ∀ (k : ℕ) (ℓ : G →* Multiplicative (Layer p k)), Surjective ℓ →
    Tendsto (fun X : ℝ => uniformProb (MarkedSpace G X)
      (fun φ => PrimitiveTest E p φ.val k ℓ)) atTop (𝓝 1)

theorem marked_primitive_rank (hG : IsPGroup p.val G)
    (hS : ∀ X, (MarkedSpace G X).Finite)
    (hne : ∀ᶠ X : ℝ in atTop, (MarkedSpace G X).Nonempty)
    (tests : PrimitiveTests E p G) :
    Tendsto (fun X : ℝ =>
      uniformProb (MarkedSpace G X) (fun φ =>
        Module.rank ℤ ((variety E).Point (fixedField φ)) =
          Module.rank ℤ ((variety E).Point ℚ))) atTop (𝓝 1) :=
  primitive_tendsto E p hG (fun φ : MarkedExt G => φ.val)
    marked_lc (fun φ => φ.property.2) (MarkedSpace G)
    (hne.mono fun X h => ⟨hS X,h⟩) (fun k ℓ φ => PrimitiveTest E p φ.val k ℓ)
    (fun _ _ _ _ => id) tests

theorem stability_of_primitive (hi : (residual E p).IsIrreducible)
    (hG : IsPGroup p.val G) (hSieve : ConductorSieveHyp G)
    (tests : PrimitiveTests E p G) : TheoremSimultaneousStability E p G :=
  theoremSimultaneousStability_of_top_rank_and_sieve E p hi hG SAV.cor10 hSieve
    (marked_primitive_rank E p hG (markedSpace_finite hSieve.kw) hSieve.nonempty tests)

theorem stability_of_finite (hi : (residual E p).IsIrreducible)
    (hG : IsPGroup p.val G) (hSieve : ConductorSieveHyp G)
    (tests : ∀ (k : ℕ) (ℓ : G →* Multiplicative (Layer p k)), Surjective ℓ →
      Tendsto (fun X : ℝ => uniformProb (MarkedSpace G X)
        (fun φ => Finite (RelativeTwist.sel (Fibre p k) E p (character φ.val ℓ))))
        atTop (𝓝 1)) : TheoremSimultaneousStability E p G :=
  theoremSimultaneousStability_of_top_rank_and_sieve E p hi hG SAV.cor10 hSieve
    (finite_tendsto E p hG (fun φ : MarkedExt G => φ.val)
      marked_lc (fun φ => φ.property.2) (MarkedSpace G)
      (hSieve.nonempty.mono fun X h => ⟨markedSpace_finite hSieve.kw X,h⟩) tests)

theorem stability_of_certified (hi : (residual E p).IsIrreducible)
    (hG : IsPGroup p.val G) (hSieve : ConductorSieveHyp G)
    (tests : ∀ (k : ℕ) (ℓ : G →* Multiplicative (Layer p k)), Surjective ℓ →
      Tendsto (fun X : ℝ => uniformProb (MarkedSpace G X)
        (fun φ => Certified E p φ.val k ℓ)) atTop (𝓝 1)) :
    TheoremSimultaneousStability E p G :=
  theoremSimultaneousStability_of_top_rank_and_sieve E p hi hG SAV.cor10 hSieve
    (certified_tendsto E p hG (fun φ : MarkedExt G => φ.val)
      marked_lc (fun φ => φ.property.2) (MarkedSpace G)
      (hSieve.nonempty.mono fun X h => ⟨markedSpace_finite hSieve.kw X,h⟩) tests)

end ECPoints.CyclicRank

#print axioms ECPoints.CyclicRank.marked_primitive_rank
#print axioms ECPoints.CyclicRank.stability_of_primitive
#print axioms ECPoints.CyclicRank.stability_of_finite
#print axioms ECPoints.CyclicRank.stability_of_certified
