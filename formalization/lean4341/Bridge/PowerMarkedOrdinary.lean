import Bridge.PowerMarkedEndpoints
import Bridge.PowerSiteSingle

/-!
# One arithmetic family for all quotient maps

Only the curve, prime, quotient height and group size enter these
counting requirements. They suffice simultaneously for all isomorphic
target groups and markings. The two counting constants can differ.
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

/-- Counts on ordinary rational primes, before marking. -/
def OrdinaryCounts (g : ℕ) : Prop :=
  ∃ (U : Type) (good : ℕ → Prop) (F : BadFields U good) (cut : ℝ → ℕ)
    (S : PrimeSet), (∀ q, MarkedData.bad E p q → q ∈ ({p} ∪ S : PrimeSet)) ∧
    Tendsto cut atTop atTop ∧
    (∃ c K : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 0 ≤ K ∧
      ∀ᶠ X : ℝ in atTop, Replacement.Split.EndpointEstimates F (cut X) S X E p g c K) ∧
    ∀ n : ℕ, p.val^(n+1) ≤ g → ∀ hk : k ≤ n,
      ∃ c K : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 0 ≤ K ∧
        ∀ᶠ X : ℝ in atTop, SingleFamily E p S k F cut n hk c K X

include odd in
theorem endpoints_of_ordinary {g : ℕ} (size : Nat.card G ≤ g)
    (h : OrdinaryCounts E p k g) : CoprimeEndpoints E p k ℓ := by
  obtain ⟨U,good,F,cut,S,hb,top,⟨b,L,hb₀,hb₁,hL,hcounts⟩,fields⟩ := h
  refine ⟨U,good,F,cut,S,hb,top,⟨b,L,hb₀,hb₁,hL,?_⟩,?_⟩
  · filter_upwards [hcounts] with X hx
    exact fun i hi n hn => hx i hi n (hn.trans size)
  intro C hC full n order hk
  have hn : p.val^(n+1) ≤ g := by
    rw [← order]
    exact (Nat.card_le_card_of_injective _ C.subtype_injective).trans size
  obtain ⟨c,K,hc,hc',hK,hprime⟩ := fields n hn hk
  refine ⟨c,Pivot.cost p n * K,hc,hc',mul_nonneg (Pivot.cost_pos p n).le hK,?_⟩
  filter_upwards [hprime] with X hx
  exact primes_of_single E p S odd k ℓ F cut hk (of_full hC order full) hx

variable [Nontrivial G]

include hi hG in
theorem images_of_ordinary (sur : Function.Surjective ℓ)
    (full : Function.Surjective (Curve.residual E p).asGroupHom →
      ∃ S : PrimeSet, Tilt.Estimates p k ℓ E S (Tilt.quota p k ℓ E S) odd)
    (coprime : (¬ p.val ∣ Nat.card (Curve.residual E p).asGroupHom.range) →
      OrdinaryCounts E p k (Nat.card G)) : ImageTests E p k odd ℓ :=
  images_of_endpoints E p k odd hi hG ℓ sur full
    (fun hd => endpoints_of_ordinary E p k odd ℓ le_rfl (coprime hd))

end ECPoints.Conductor.Primitive
#print axioms ECPoints.Conductor.Primitive.endpoints_of_ordinary
#print axioms ECPoints.Conductor.Primitive.images_of_ordinary
