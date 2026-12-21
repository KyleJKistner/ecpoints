import Bridge.PowerLOSUniform
import Bridge.PowerThinCoprime
import Bridge.PowerReplacementSparseLoss

/-!
# Coprime residual image from a bounded-degree counting law over the rationals

No curve-specific or conductor-dependent prime estimate is left in this branch.
The law is a hypothesis, including sparsity and the uniform single-class estimate.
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


include odd hi in
theorem field_of_law {g : ℕ} (W : RationalLaw (Split.commonDegree E p g)) :
    FieldEstimate E p g := by
  let T := (bad_finite E p).toFinset
  let S := ({p} ∪ T : PrimeSet)
  let D := Split.commonDegree E p g
  have b : 2 ≤ D := le_max_left _ _
  have hb : ∀ q, MarkedData.bad E p q → q ∈ S := by
    intro q hq
    exact Finset.mem_union_right _ ((bad_finite E p).mem_toFinset.mpr hq)
  obtain ⟨c,hc,hc',K,hK,hab⟩ := Sparse.absorb D S.card W.c_pos
  refine ⟨_,_,W.family S b, Limits.threshold,T,hb,Limits.threshold_top,c,K,hc,hc',hK,?_⟩
  have hu := W.uniform S b (Split.lower E p) (fun n => (Split.lower_galois E p n).1)
    (fun n => (Split.lower_galois E p n).2) g
  filter_upwards [hu,hab,eventually_ge_atTop (1 : ℝ)] with X h a hx
  intro n hn P hp hP safe t ht _
  have hl : n < g := (Split.common_degree E p n odd hi hn).1
  exact ⟨W.error t,a t ht,h n hl P hp (hP.trans (le_self_pow₀ hx (by decide))) safe t ht⟩

variable [Nontrivial G]

include hi hG in
theorem images_of_law {g : ℕ} (size : Nat.card G ≤ g) (sur : Function.Surjective ℓ)
    (full : Function.Surjective (Curve.residual E p).asGroupHom →
      ∃ S : PrimeSet, Tilt.Estimates p k ℓ E S (Tilt.quota p k ℓ E S) odd)
    (law : (¬ p.val ∣ Nat.card (Curve.residual E p).asGroupHom.range) →
      Nonempty (RationalLaw (Split.commonDegree E p g))) : ImageTests E p k odd ℓ :=
  images_of_field E p k odd hi hG ℓ size sur full
    (fun hd => field_of_law E p odd hi (law hd).some)

include hi hG in
/-- The same law suffices simultaneously for all surjective projections
from groups of size at most g. There is no hypothesis on the starting rank. -/
theorem tight_coprime {g : ℕ} (size : Nat.card G ≤ g) (sur : Function.Surjective ℓ)
    (hd : ¬ p.val ∣ Nat.card (Curve.residual E p).asGroupHom.range)
    (W : RationalLaw (Split.commonDegree E p g)) :
    TightAt ℓ (family E p k odd ℓ) := by
  have placed := placed_of_field E p k odd hi hG ℓ size hd (field_of_law E p odd hi W)
  obtain ⟨_,_,F,T,S,_,covers,top,tests⟩ := silent_of_placed E p k odd hi hG ℓ sur placed
  exact tight_of_silent E p k odd hi hG ℓ F T S covers top tests

end ECPoints.Conductor.Primitive
#print axioms ECPoints.Conductor.Primitive.tight_coprime
#print axioms ECPoints.Conductor.Primitive.field_of_law
#print axioms ECPoints.Conductor.Primitive.images_of_law
