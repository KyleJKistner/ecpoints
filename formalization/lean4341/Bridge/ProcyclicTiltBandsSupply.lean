import Bridge.ProcyclicTiltBandsMany

/-!
# Fixed full inertia type with an unbounded supply and an extra position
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

include hi hC in
theorem ample (m : ℕ) :
    rare (fun X (φ : ↥(MarkedSpace G X)) => ¬room E p k ℓ T hp hG C m X φ) := by
  obtain ⟨n,hn⟩ := PowerLocal.Pivot.cyclic_card p C hG hC
  exact many E p k ℓ T hp hG hC hn hi (fun _ => m)
    (tendsto_const_nhds.div_atTop scale_top)

include hi in
theorem abundant (hs : Function.Surjective ℓ) :
    ∃ C ∈ cyclicSubgroups G, C.map ℓ = ⊤ ∧
    ∃ n : ℕ, Nat.card C = p.val^(n+1) ∧ k ≤ n ∧
    ∀ m : ℝ → ℕ, Tendsto (fun X => (m X : ℝ) / scale X) atTop (𝓝 0) →
      rare (fun X (φ : ↥(MarkedSpace G X)) => ¬room E p k ℓ T hp hG C (m X) X φ) := by
  obtain ⟨C,hC,n,hn,full⟩ := PowerLocal.Pivot.exists_full p k ℓ hG hs
  have hd := PowerLocal.Pivot.degree_le_height p k ℓ C hn
  rw [(PowerLocal.Pivot.degree_full_iff p k ℓ C).mpr full] at hd
  exact ⟨C,hC,full,n,hn,Nat.le_of_succ_le_succ hd,many E p k ℓ T hp hG hC hn hi⟩

include hi in
theorem fixed_supply (hs : Function.Surjective ℓ) :
    ∃ C ∈ cyclicSubgroups G, C.map ℓ = ⊤ ∧
    ∀ m : ℕ, rare (fun X (φ : ↥(MarkedSpace G X)) => ¬room E p k ℓ T hp hG C m X φ) := by
  obtain ⟨C,hC,_,_,full⟩ := PowerLocal.Pivot.exists_full p k ℓ hG hs
  exact ⟨C,hC,full,ample E p k ℓ T hp hG hC hi⟩

end ECPoints.Exclusion.Pair.Sites

#print axioms ECPoints.Exclusion.Pair.Sites.ample
#print axioms ECPoints.Exclusion.Pair.Sites.abundant
#print axioms ECPoints.Exclusion.Pair.Sites.fixed_supply
