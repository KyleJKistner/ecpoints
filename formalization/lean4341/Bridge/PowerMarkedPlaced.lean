import Bridge.PowerMarkedEndpoint
import Bridge.PowerMarkedStability

/-!
# A single interface for the endpoint and split tests

The full-image inputs only involve the width-one estimate. In the
coprime case the sampling and rank comparisons use the same marks.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000

namespace ECPoints.Conductor.Primitive
open ECPoints.Statement ECPoints.Resample ECPoints.Global.RelativeVariety
open ECPoints.PowerLocal.Replacement ECPoints.PowerLocal
open ECPoints.Exclusion ECPoints.Global.NorthBridge
open Selmer.Support Filter HaarFinite
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] (hG : IsPGroup p.val G)
  (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (X : ℝ)
  {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℝ → ℕ)

open ECPoints.PowerLocal.Conditioning

open ECPoints.Curve.Sampling.Moments.Counts

/-- The tolerances and full inertia order may depend on the subgroup.
The finite set S is chosen before the silent interval is drawn. -/
def PlacedInput : Prop :=
  ∃ (U : Type) (good : ℕ → Prop) (F : BadFields U good) (T : ℝ → ℕ)
    (S : PrimeSet), (∀ q, MarkedData.bad E p q → q ∈ ({p} ∪ S : PrimeSet)) ∧
    Tendsto T atTop atTop ∧ ∀ C ∈ cyclicSubgroups G, C.map ℓ = ⊤ →
      ∀ n : ℕ, Nat.card C = p.val^(n+1) → k+1 ≤ n+1 → AtPivot E p k odd hG ℓ F T S C n

variable [Nontrivial G]

include hi in
theorem silent_of_placed (sur : Function.Surjective ℓ) (h : PlacedInput E p k odd hG ℓ) :
    SilentInput E p k odd ℓ := by
  obtain ⟨U,good,F,T,S,hb,top,tests⟩ := h
  obtain ⟨C,hC,full,n,order,large,one⟩ := fixed_pivot E p k odd hi hG ℓ F T S hb sur
  obtain ⟨M,hM⟩ := one (tests C hC full n order large)
  exact ⟨U,good,F,T,{p} ∪ S,M,hb,top,hM⟩

include hi in
theorem tests_of_placed (sur : Function.Surjective ℓ)
    (full : Function.Surjective (Curve.residual E p).asGroupHom →
      ∃ S : PrimeSet, Tilt.Estimates p k ℓ E S (Tilt.quota p k ℓ E S) odd)
    (coprime : (¬ p.val ∣ Nat.card (Curve.residual E p).asGroupHom.range) →
      PlacedInput E p k odd hG ℓ) : ImageTests E p k odd ℓ :=
  ⟨full,fun h => silent_of_placed E p k odd hi hG ℓ sur (coprime h)⟩

end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.silent_of_placed
#print axioms ECPoints.Conductor.Primitive.tests_of_placed
