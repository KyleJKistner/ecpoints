import Bridge.HaarFinitePivot
import Bridge.PowerLocalPivotGenerator

/-!
# The auxiliary width-zero position for a cyclic quotient

The subgroup is fixed before sampling. With probability tending to one
a complete interval contains a prime of that type and width zero.
At this prime the projected inertia is the whole cyclic quotient.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6400

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top

variable {G : Type} [CommGroup G] [Fintype G] [Nontrivial G]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
attribute [local instance] isGalois_fixedField
variable (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1))))

include hp hG in
theorem full_pivot (hi : (residual E p).IsIrreducible) (hs : Function.Surjective ℓ) :
    ∃ C ∈ cyclicSubgroups G, C.map ℓ = ⊤ ∧ rare (fun X (φ : ↥(MarkedSpace G X)) =>
      ¬ ∃ q, pivotAt E p T C X φ.val q ∧
        ECPoints.PowerLocal.inertiaImage p k (ℓ.comp φ.val.val) q = ⊤) := by
  obtain ⟨C,hC,n,hn,htop⟩ := Pivot.exists_full p k ℓ hG hs
  refine ⟨C,hC,htop,?_⟩
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun X => by
    have : Finite (Characters G X) := finite_characters p hp hG X
    exact Finite.of_injective _ (markedEquiv p hp hG X).injective
  apply (missing_pivot E p T hp hG hC hn hi).subset
  intro X φ h
  rintro ⟨q,hq⟩
  exact h ⟨q,hq,Pivot.full p k ℓ hq.2.2 htop⟩

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.full_pivot
