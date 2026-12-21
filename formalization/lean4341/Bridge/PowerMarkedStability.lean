import Bridge.PowerMarkedImages
import Bridge.CyclicDiscRank

/-!
# Stability from the two residual-image estimates and mixed differences

The cyclic exponential moment is separate. No rank-moment hypothesis is
used to deduce simultaneous stability or the geometric joint law.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 8700

namespace ECPoints.Conductor.HaarFinite
open ECPoints.Statement ECPoints.Curve ECPoints.Global.RelativeVariety
open ECPoints.CyclicRank ECPoints.Conductor.Primitive Fields
open scoped Classical Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] (hG : IsPGroup p.val G)

structure MarkedTests (G : Type) [CommGroup G] [Fintype G] : Prop where
  images : ∀ (k : ℕ) (ℓ : G →* Sampling.Cyclic p (k+1)),
    Function.Surjective ℓ → ImageTests E p k hp ℓ
  switches : ∀ (k : ℕ) (ℓ : G →* Sampling.Cyclic p (k+1)),
    Function.Surjective ℓ → ∀ d m, ∃ n ≥ m, ElementaryInput ℓ (family E p k hp ℓ) d n

variable [Nontrivial G]

include hi hG in
theorem stability_of_marked (a : MarkedTests E p hp G) :
    TheoremSimultaneousStability E p G ∧ RealizedJoint E p G := by
  have s := Tame.marked_sieve G p hp hG
  have law : CanonicalJoint E p hp G := by
    intro k ℓ hℓ
    refine jointAt_of_arrays E p hp s.kw s.nonempty k ℓ (family E p k hp ℓ)
      (tight_of_images E p k hp hi hG ℓ hℓ (a.images k ℓ hℓ)) ?_
    intro d m
    obtain ⟨n,hn,tests⟩ := a.switches k ℓ hℓ d m
    exact ⟨n,hn,quotient_arrayInput_of_elementary ℓ (family E p k hp ℓ) d n hp tests⟩
  exact ⟨stable_of_canonical E p hp hi hG s law,(canonical_iff_realized E p hp).mp law⟩

theorem realized_of_marked
    (h : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (hp : 3 ≤ p.val)
      (_hi : (residual E p).IsIrreducible)
      (G : Type) [CommGroup G] [Fintype G] (_hG : IsPGroup p.val G) [Nontrivial G],
      MarkedTests E p hp G)
    (rank : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (_hp : 3 ≤ p.val)
      (_hi : (residual E p).IsIrreducible),
      SignedMoments E p ∨ SmithRank E p ∨ CofinalRank E p) : TheoremIrreducibleRealized := by
  intro E hE p hp hi G cG fG hG nG
  obtain ⟨stab,law⟩ := stability_of_marked E p hp hi hG (h E p hp hi G hG)
  refine ⟨stab,fun e => cyclic_of_stable E p (Tame.marked_sieve G p hp hG) stab e ?_,law⟩
  rcases rank E p hp hi with b | b | b
  · exact bound_of_signed E p hp hi b
  · exact rank_bound E p hp b
  · exact cyclic_of_cofinal E p hp b

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.stability_of_marked
#print axioms ECPoints.Conductor.HaarFinite.realized_of_marked
