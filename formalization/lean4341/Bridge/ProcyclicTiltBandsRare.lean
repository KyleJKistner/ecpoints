import Bridge.ProcyclicTiltBandsAll
import Bridge.PowerThinMarked

/-!
# The actual baseline is ready and every occupied interval is thick
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxErrors 3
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
    {C : Subgroup G} (hC : C ∈ cyclicSubgroups G)
    (hi : (residual E p).IsIrreducible)

include hC hi in
theorem band_rare_growing (N : ℝ → ℕ)
    (hn : Tendsto (fun X => (N X : ℝ) / scale X) atTop (𝓝 0)) :
    rare (fun X (a : ↥(MarkedSpace G X)) =>
      ¬ (room E p k ℓ T hp hG C (N X) X a ∧
        Thin.all_occupied X (reduced T (markedCoordinates p hp hG a)))) := by
  have ng : Nontrivial G := by
    rcases subsingleton_or_nontrivial G with h|h
    · exact False.elim (((mem_cyclicSubgroups G).mp hC).1
        ((Subgroup.eq_bot_iff_forall _).mpr (fun _ _ => Subsingleton.elim _ _)))
    · exact h
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun X => by
    have : Finite (Characters G X) := finite_characters p hp hG X
    exact Finite.of_injective _ (markedEquiv p hp hG X).injective
  obtain ⟨n,order⟩ := PowerLocal.Pivot.cyclic_card p C hG hC
  apply ((many E p k ℓ T hp hG hC order hi N hn).union (Thin.marked p T hp hG)).subset
  exact fun _ _ h => not_and_or.mp h

include hC hi in
theorem band_rare (N : ℕ) :
    rare (fun X (a : ↥(MarkedSpace G X)) =>
      ¬ (room E p k ℓ T hp hG C N X a ∧
        Thin.all_occupied X (reduced T (markedCoordinates p hp hG a)))) :=
  band_rare_growing E p k ℓ T hp hG hC hi (fun _ => N)
    (tendsto_const_nhds.div_atTop scale_top)

include hi in
theorem band_supply (hs : Function.Surjective ℓ) :
    ∃ C ∈ cyclicSubgroups G, C.map ℓ = ⊤ ∧
      ∀ N : ℕ, rare (fun X (a : ↥(MarkedSpace G X)) =>
        ¬ (room E p k ℓ T hp hG C N X a ∧
          Thin.all_occupied X (reduced T (markedCoordinates p hp hG a)))) := by
  obtain ⟨C,hC,_,_,full⟩ := PowerLocal.Pivot.exists_full p k ℓ hG hs
  exact ⟨C,hC,full,band_rare E p k ℓ T hp hG hC hi⟩

end ECPoints.Exclusion.Pair.Sites

#print axioms ECPoints.Exclusion.Pair.Sites.band_rare_growing
#print axioms ECPoints.Exclusion.Pair.Sites.band_rare
#print axioms ECPoints.Exclusion.Pair.Sites.band_supply
