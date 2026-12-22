import Bridge.ProcyclicTiltDegreeCurveFree
import Bridge.CyclicDiscRank
import Bridge.PowerMarkedStability

/-!
# Stability with the two residual cases combined

For a fixed curve and group a single bounded-degree prime law suffices for
tightness at every projected order. The switch tests are kept separate.
The cofinal moment input is used only for the cyclic exponential moments.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000

namespace ECPoints.Conductor.HaarFinite
open ECPoints.Statement ECPoints.Curve ECPoints.Global.RelativeVariety
open ECPoints.CyclicRank ECPoints.Conductor.Primitive Fields
open ECPoints.Exclusion ECPoints.Curve.Sampling.Moments.Counts.Tilt
open scoped Classical Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] [Nontrivial G]
  (hG : IsPGroup p.val G)

def MarkedSwitchTests (G : Type) [CommGroup G] [Fintype G] : Prop :=
  ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))),
    Function.Surjective ℓ → ∀ d m, ∃ n ≥ m, ElementaryInput ℓ (family E p k hp ℓ) d n

include hi hG in
theorem stability_of_tight_tests
    (tight : ∀ k, ∀ ℓ : G →* Sampling.Cyclic p (k+1), Function.Surjective ℓ →
      TightAt ℓ (family E p k hp ℓ)) (tests : MarkedSwitchTests E p hp G) :
    TheoremSimultaneousStability E p G ∧ RealizedJoint E p G := by
  have s := Tame.marked_sieve G p hp hG
  have law : CanonicalJoint E p hp G := by
    intro k ℓ hℓ
    refine jointAt_of_arrays E p hp s.kw s.nonempty k ℓ (family E p k hp ℓ)
      (tight k ℓ hℓ) ?_
    intro d m
    obtain ⟨n,hn,h⟩ := tests k ℓ hℓ d m
    exact ⟨n,hn,quotient_arrayInput_of_elementary ℓ (family E p k hp ℓ) d n hp h⟩
  exact ⟨stable_of_canonical E p hp hi hG s law,(canonical_iff_realized E p hp).mp law⟩

include hi hG in
theorem stability_of_prime_law
    (W : RationalLaw (Degree.bound E p (Nat.card G))) (tests : MarkedSwitchTests E p hp G) :
    TheoremSimultaneousStability E p G ∧ RealizedJoint E p G :=
  stability_of_tight_tests E p hp hi hG
    (fun k ℓ hℓ => Degree.uniform p k ℓ E hp hG hℓ hi le_rfl W) tests

include hi hG in
theorem stability_of_group_bound
    (W : RationalLaw ((Nat.card G)^10)) (tests : MarkedSwitchTests E p hp G) :
    TheoremSimultaneousStability E p G ∧ RealizedJoint E p G :=
  stability_of_tight_tests E p hp hi hG
    (fun k ℓ hℓ => Degree.all_odd p k ℓ E hp hG hℓ hi le_rfl W) tests

theorem realized_of_prime_law
    (primes : ∀ D : ℕ, 2 ≤ D → Nonempty (RationalLaw D))
    (tests : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (hp : 3 ≤ p.val)
      (_hi : (residual E p).IsIrreducible)
      (G : Type) [CommGroup G] [Fintype G] (_hG : IsPGroup p.val G) [Nontrivial G],
      MarkedSwitchTests E p hp G)
    (rank : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (_hp : 3 ≤ p.val)
      (_hi : (residual E p).IsIrreducible),
      SignedMoments E p ∨ SmithRank E p ∨ CofinalRank E p) : TheoremIrreducibleRealized := by
  intro E hE p hp hi G cG fG hG nG
  obtain ⟨W⟩ := primes (Degree.bound E p (Nat.card G))
    ((le_max_left 2 _).trans (le_max_left _ _))
  obtain ⟨stab,law⟩ := stability_of_prime_law E p hp hi hG W (tests E p hp hi G hG)
  refine ⟨stab,fun e => cyclic_of_stable E p (Tame.marked_sieve G p hp hG) stab e ?_,law⟩
  rcases rank E p hp hi with b | b | b
  · exact bound_of_signed E p hp hi b
  · exact rank_bound E p hp b
  · exact cyclic_of_cofinal E p hp b

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.stability_of_group_bound
#print axioms ECPoints.Conductor.HaarFinite.stability_of_prime_law
#print axioms ECPoints.Conductor.HaarFinite.realized_of_prime_law
