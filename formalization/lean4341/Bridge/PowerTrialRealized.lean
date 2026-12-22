import Bridge.PowerTrialStability
import Bridge.CommonHistoryOutsideNormalized

/-!
# The realized theorem from two external estimates

The moment estimate is used only for the cyclic statistic. Both
stability and the full joint law were obtained without this input.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

namespace ECPoints.Conductor.HaarFinite
open ECPoints.Statement ECPoints.Curve ECPoints.Global.RelativeVariety
open ECPoints.CyclicRank ECPoints.Conductor.Primitive Fields
open ECPoints.Exclusion ECPoints.Curve.Sampling.Moments.Counts.Tilt
open scoped Classical Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] [Nontrivial G]
  (hG : IsPGroup p.val G)


def RankInput : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (_hp : 3 ≤ p.val)
    (_hi : (residual E p).IsIrreducible),
    SignedMoments E p ∨ SmithRank E p ∨ CofinalRank E p

theorem realized_of_ideals (primes : AllIdealLaws) (rank : RankInput) :
    TheoremIrreducibleRealized := by
  intro E hE p hp hi G cG fG hG nG
  obtain ⟨stab,law⟩ := stability_of_ideals E p hp hi hG primes
  refine ⟨stab,fun e => cyclic_of_stable E p (Tame.marked_sieve G p hp hG) stab e ?_,law⟩
  rcases rank E p hp hi with b | b | b
  · exact bound_of_signed E p hp hi b
  · exact rank_bound E p hp b
  · exact cyclic_of_cofinal E p hp b

theorem realized_of_classes (primes : AllClassLaws) (rank : RankInput) :
    TheoremIrreducibleRealized :=
  realized_of_ideals primes.ideals rank

theorem realized_of_prime_and_smith
    (primes : AllIdealLaws)
    (moments : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
      (_hp : 3 ≤ p.val) (_hi : (residual E p).IsIrreducible), Outside.SmithII p E) :
    TheoremIrreducibleRealized :=
  realized_of_ideals primes fun E _ p hp hi =>
    .inl (Outside.SmithII.signed p hp E hi (moments E p hp hi))

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.realized_of_ideals
#print axioms ECPoints.Conductor.HaarFinite.realized_of_classes
#print axioms ECPoints.Conductor.HaarFinite.realized_of_prime_and_smith
