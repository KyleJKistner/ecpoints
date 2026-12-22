import Bridge.ProcyclicTiltBandsArchive

/-!
# A simultaneous pool for all inertia types
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Exclusion.Pair.Sites
open Filter Finset
open scoped Topology Classical



open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top
open ECPoints.PowerLocal.Box
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Global.NorthBridge
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 180000

variable {G : Type} [CommGroup G] [Fintype G]
  {T : PrimeSet} {X : ℝ} {p : Nat.Primes} {k n : ℕ}

open ECPoints.Curve
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1))))
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    {C : Subgroup G} (hC : C ∈ cyclicSubgroups G) (order : Nat.card C = p.val^(n+1))
    (hi : (residual E p).IsIrreducible)

variable [Nontrivial G]

include hi in
theorem all_types (m : ℝ → ℕ)
    (hm : Tendsto (fun X => (m X : ℝ) / scale X) atTop (𝓝 0)) :
    rare (fun X (φ : ↥(MarkedSpace G X)) => ∃ C ∈ cyclicSubgroups G,
      ¬room E p k ℓ T hp hG C (m X) X φ) := by
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun X => by
    have : Finite (Characters G X) := finite_characters p hp hG X
    exact Finite.of_injective _ (markedEquiv p hp hG X).injective
  refine rare.finite (cyclicSubgroups G)
    (fun C X φ => ¬room E p k ℓ T hp hG C (m X) X φ) ?_
  intro C hC
  obtain ⟨n,hn⟩ := PowerLocal.Pivot.cyclic_card p C hG hC
  exact many E p k ℓ T hp hG hC hn hi m hm

include hi in
theorem adaptive_type (m : ℕ)
    (select : ∀ X, ↥(MarkedSpace G X) → ↥(cyclicSubgroups G)) :
    rare (fun X (φ : ↥(MarkedSpace G X)) =>
      ¬room E p k ℓ T hp hG (select X φ).val m X φ) := by
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun X => by
    have : Finite (Characters G X) := finite_characters p hp hG X
    exact Finite.of_injective _ (markedEquiv p hp hG X).injective
  apply (all_types E p k ℓ T hp hG hi (fun _ => m)
    (tendsto_const_nhds.div_atTop scale_top)).subset
  exact fun X φ h => ⟨(select X φ).val,(select X φ).property,h⟩

end ECPoints.Exclusion.Pair.Sites

#print axioms ECPoints.Exclusion.Pair.Sites.all_types
#print axioms ECPoints.Exclusion.Pair.Sites.adaptive_type
