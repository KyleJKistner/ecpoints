import Bridge.PowerReplacementSparseReading
import Bridge.PowerThinCoprime

/-!
# The coprime branch from splitting counts alone

The sites and rank comparisons are unchanged. Doubling the silent-site
constant absorbs the two identity-class errors and deletion of the fixed
set. The rank comparison still uses a single splitting class per field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1820000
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

def IdentityInput (g : ℕ) : Prop :=
  ∃ (U : Type) (good : ℕ → Prop) (F : BadFields U good) (cut : ℝ → ℕ)
    (S : PrimeSet), (∀ q, MarkedData.bad E p q → q ∈ ({p} ∪ S : PrimeSet)) ∧
    Tendsto cut atTop atTop ∧
    ∃ c K : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 0 ≤ K ∧
      ∀ᶠ X : ℝ in atTop, Replacement.Split.IdentityEstimate E p S g F cut c K X

include odd hi in
theorem identity_of_field {g : ℕ} (h : FieldEstimate E p g) : IdentityInput E p g := by
  obtain ⟨U,good,F,cut,S,hb,top,c,K,hc,hc',hK,hest⟩ := h
  refine ⟨U,good,F,cut,S,hb,top,c,K,hc,hc',hK,?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),hest] with X hx hh
  exact Replacement.Split.identity_of_estimate E p S g F cut hb odd hi hx hh

variable [Nontrivial G]

include hi in
theorem placed_of_identity {g : ℕ} (size : Nat.card G ≤ g)
    (hd : ¬ p.val ∣ Nat.card (Curve.residual E p).asGroupHom.range)
    (h : IdentityInput E p g) : PlacedInput E p k odd hG ℓ := by
  obtain ⟨U,good,F,cut,S,hb,top,c,K,hc,hc',hK,hest⟩ := h
  let D := Replacement.Split.commonDegree E p g
  have split : ∀ᶠ X : ℝ in atTop,
      Replacement.Split.PrimeCountBounds F (cut X) S X E p (Nat.card G) c ((D : ℝ) * K) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),hest] with X hx hh
    exact fun i hi' he n hn => Replacement.Split.bounds_of_identity E p S g F cut
      hb odd hi hx hh i hi' he n (hn.trans size)
  refine ⟨U,good,F,cut,S,hb,top,?_⟩
  intro C hC full n order big
  have H : InertiaType ℓ C n k := of_full hC order full
  have hn : p.val^(n+1) ≤ g := by
    rw [← order]
    exact (Nat.card_le_card_of_injective _ C.subtype_injective).trans size
  obtain ⟨δ,hδ,cover⟩ := Seed.count_placement ℓ hb H F cut odd hG hi hd hc hc'
    (mul_nonneg (Nat.cast_nonneg D) hK) split
  refine ⟨1,δ,c,Pivot.cost p n * (2 * K),1,hδ,hc,hc',
    mul_nonneg (Pivot.cost_pos p n).le (by positivity),zero_lt_one,?_,cover⟩
  apply site_rare_of_counts E p S odd hG k ℓ F cut δ top
  filter_upwards [eventually_gt_atTop (1 : ℝ),hest] with X hx hh
  exact Replacement.Split.reading_of_identity E p S g F cut hb odd hi hd k ℓ H
    (Nat.le_of_succ_le_succ big) hn hx hh

include hi hG in
theorem images_of_identity {g : ℕ} (size : Nat.card G ≤ g) (sur : Function.Surjective ℓ)
    (full : Function.Surjective (Curve.residual E p).asGroupHom →
      ∃ S : PrimeSet, Tilt.Estimates p k ℓ E S (Tilt.quota p k ℓ E S) odd)
    (coprime : (¬ p.val ∣ Nat.card (Curve.residual E p).asGroupHom.range) →
      IdentityInput E p g) : ImageTests E p k odd ℓ :=
  tests_of_placed E p k odd hi hG ℓ sur full
    (fun hd => placed_of_identity E p k odd hi hG ℓ size hd (coprime hd))

end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.identity_of_field
#print axioms ECPoints.Conductor.Primitive.placed_of_identity
#print axioms ECPoints.Conductor.Primitive.images_of_identity
