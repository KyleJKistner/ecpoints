import Bridge.HaarFiniteSieve
import Bridge.HaarFiniteTarget

/-!
# The geometric theorem reduced to the three remaining arithmetic inputs

The marked conductor sieve is a theorem for all groups in this target.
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

/-- Outstanding inputs for a fixed curve, prime and group. -/
structure RemainingInputs (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (hp : 3 ≤ p.val) (G : Type) [CommGroup G] [Fintype G] where
  tight : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))),
    Function.Surjective ℓ → TightAt ℓ (family E p k hp ℓ)
  switches : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))),
    Function.Surjective ℓ → ∀ d m, ∃ n ≥ m, ElementaryInput ℓ (family E p k hp ℓ) d n
  signed : Nonempty (G ≃* Multiplicative (ZMod p.val)) → SignedMoments E p

def RemainingInputs.arithmetic {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
    {hp : 3 ≤ p.val} {G : Type} [CommGroup G] [Fintype G] [Nontrivial G]
    (a : RemainingInputs E p hp G) (hG : IsPGroup p.val G) : ArithmeticInputs E p hp G :=
  ⟨Tame.marked_sieve G p hp hG,a.tight,a.switches,a.signed⟩

/-- The reduction, conditional on tightness, switch estimates and signed moments. -/
theorem realized_of_three
    (h : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (hp : 3 ≤ p.val)
      (_hi : (residual E p).IsIrreducible)
      (G : Type) [CommGroup G] [Fintype G] (_hG : IsPGroup p.val G) [Nontrivial G],
      Nonempty (RemainingInputs E p hp G)) : TheoremIrreducibleRealized := by
  intro E hE p hp hi G cG fG hG nG
  exact realized_slice E p hp hi hG ((h E p hp hi G hG).some.arithmetic hG)

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.realized_of_three
