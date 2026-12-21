import Bridge.HaarFiniteRealization
import Bridge.HaarFiniteElementaryTransfer
import Bridge.CyclicResidual

/-!
# The irreducible target for geometrically realized twists

The stability and moment clauses are exactly those of Bridge.Statement.
The Haar clause ranges over all geometric realizations compatible with
inverse rotation. The canonical construction supplies a witness at each
projected character. The last theorem is a conditional reduction.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 9000

namespace ECPoints.Conductor.HaarFinite
open Filter Topology ECPoints.Statement ECPoints.Curve
open ECPoints.CyclicRank ECPoints.Global.RelativeVariety
open scoped Classical Fin.CommRing

/-- The three manuscript conclusions with the geometric action specified. -/
def TheoremIrreducibleRealized : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (_hp : 3 ≤ p.val)
    (_hi : (residual E p).IsIrreducible)
    (G : Type) [CommGroup G] [Fintype G] (_hG : IsPGroup p.val G) [Nontrivial G],
    TheoremSimultaneousStability E p G ∧
    (Nonempty (G ≃* Multiplicative (ZMod p.val)) → TheoremCyclicExpMoments E p) ∧
    RealizedJoint E p G

/-- The earlier statement suffices, with no converse assumed. -/
theorem realized_of_universal (h : TheoremIrreducible) : TheoremIrreducibleRealized := by
  intro E hE p hp hi G cG fG hG nG
  obtain ⟨s, m, j⟩ := h E p hp hi G hG
  exact ⟨s, m, (canonical_iff_realized E p hp).mp (canonical_of_universal E p hp j)⟩

/-- Outstanding inputs for a fixed curve, prime and group. -/
structure ArithmeticInputs (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (hp : 3 ≤ p.val) (G : Type) [CommGroup G] [Fintype G] where
  sieve : ConductorSieveHyp G
  tight : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))),
    Function.Surjective ℓ → TightAt ℓ (family E p k hp ℓ)
  switches : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))),
    Function.Surjective ℓ → ∀ d m, ∃ n ≥ m, ElementaryInput ℓ (family E p k hp ℓ) d n
  signed : Nonempty (G ≃* Multiplicative (ZMod p.val)) → SignedMoments E p

/-- A reduction to the arithmetic inputs for one group. -/
theorem realized_slice (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    {G : Type} [CommGroup G] [Fintype G] (hG : IsPGroup p.val G)
    (a : ArithmeticInputs E p hp G) :
    TheoremSimultaneousStability E p G ∧
    (Nonempty (G ≃* Multiplicative (ZMod p.val)) → TheoremCyclicExpMoments E p) ∧
    RealizedJoint E p G := by
  have law : CanonicalJoint E p hp G := by
    intro k ℓ hℓ
    refine jointAt_of_arrays E p hp a.sieve.kw a.sieve.nonempty k ℓ
      (family E p k hp ℓ) (a.tight k ℓ hℓ) ?_
    intro d m
    obtain ⟨n, hmn, h⟩ := a.switches k ℓ hℓ d m
    exact ⟨n, hmn, quotient_arrayInput_of_elementary ℓ (family E p k hp ℓ) d n hp h⟩
  have stab := stable_of_canonical E p hp hi hG a.sieve law
  refine ⟨stab, ?_, (canonical_iff_realized E p hp).mp law⟩
  intro he
  exact cyclic_of_stable E p a.sieve stab he (bound_of_signed E p hp hi (a.signed he))

/-- Conditional on all four inputs for each curve, prime and group. -/
theorem realized_of_arithmetic
    (h : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (hp : 3 ≤ p.val)
      (_hi : (residual E p).IsIrreducible)
      (G : Type) [CommGroup G] [Fintype G] (_hG : IsPGroup p.val G) [Nontrivial G],
      Nonempty (ArithmeticInputs E p hp G)) : TheoremIrreducibleRealized := by
  intro E hE p hp hi G cG fG hG nG
  exact realized_slice E p hp hi hG (h E p hp hi G hG).some

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.realized_of_universal
#print axioms ECPoints.Conductor.HaarFinite.realized_slice
#print axioms ECPoints.Conductor.HaarFinite.realized_of_arithmetic
