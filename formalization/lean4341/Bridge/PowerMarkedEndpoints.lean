import Bridge.PowerSiteRare
import Bridge.PowerReplacementPlacement
import Bridge.PowerMarkedPlaced

/-!
# A coprime-image input stated only in terms of cumulative prime estimates

The two estimates can have different implied constants and exponential
rates. Neither estimate refers to a particular marked sample or to the
distribution of its Selmer ranks.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000

namespace ECPoints.Conductor.Primitive
open ECPoints.Statement ECPoints.Resample ECPoints.Global.RelativeVariety
open ECPoints.PowerLocal.Replacement ECPoints.PowerLocal
open ECPoints.Exclusion ECPoints.Global.NorthBridge
open Selmer.Support Filter HaarFinite
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ConductorBands.SilentBand

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] (hG : IsPGroup p.val G)
  (ℓ : G →* Multiplicative (ZMod (p.val^(k+1))))

/-- The uniform split counts and silent-site estimates use one
exceptional set, with the cutoff chosen before the marked draw. -/
def CoprimeEndpoints : Prop :=
  ∃ (U : Type) (good : ℕ → Prop) (F : BadFields U good) (cut : ℝ → ℕ)
    (S : PrimeSet), (∀ q, MarkedData.bad E p q → q ∈ ({p} ∪ S : PrimeSet)) ∧
    Tendsto cut atTop atTop ∧
    (∃ c K : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 0 ≤ K ∧
      ∀ᶠ X : ℝ in atTop, Replacement.Split.EndpointEstimates F (cut X) S X E p (Nat.card G) c K) ∧
    ∀ C ∈ cyclicSubgroups G, C.map ℓ = ⊤ → ∀ n : ℕ, Nat.card C = p.val^(n+1) → k ≤ n →
      ∃ c K : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 0 ≤ K ∧
        ∀ᶠ X : ℝ in atTop, PrimeEstimates E p S k ℓ F cut C n c K X

variable [Nontrivial G]

include hi in
theorem placed_of_endpoints (hd : ¬ p.val ∣ Nat.card (Curve.residual E p).asGroupHom.range)
    (h : CoprimeEndpoints E p k ℓ) : PlacedInput E p k odd hG ℓ := by
  obtain ⟨U,good,F,cut,S,hb,top,⟨b,L,hb₀,hb₁,hL,hcounts⟩,fields⟩ := h
  refine ⟨U,good,F,cut,S,hb,top,?_⟩
  intro C hC full n order big
  obtain ⟨δ,hδ,place⟩ := Seed.placement ℓ hb (of_full hC order full) F cut odd hG
    hi hd hb₀ hb₁ hL hcounts
  obtain ⟨c,K,hc,hc',hK,hprime⟩ := fields C hC full n order (Nat.le_of_succ_le_succ big)
  exact ⟨1,δ,c,K,1,hδ,hc,hc',hK,zero_lt_one,
    site_rare E p S odd hG k ℓ F cut δ top hprime,place⟩

include hi hG in
theorem images_of_endpoints (sur : Function.Surjective ℓ)
    (full : Function.Surjective (Curve.residual E p).asGroupHom →
      ∃ S : PrimeSet, Tilt.Estimates p k ℓ E S (Tilt.quota p k ℓ E S) odd)
    (coprime : (¬ p.val ∣ Nat.card (Curve.residual E p).asGroupHom.range) →
      CoprimeEndpoints E p k ℓ) : ImageTests E p k odd ℓ :=
  tests_of_placed E p k odd hi hG ℓ sur full
    (fun hd => placed_of_endpoints E p k odd hi hG ℓ hd (coprime hd))

end ECPoints.Conductor.Primitive
#print axioms ECPoints.Conductor.Primitive.placed_of_endpoints
#print axioms ECPoints.Conductor.Primitive.images_of_endpoints
