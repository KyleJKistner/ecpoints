import Bridge.PowerReplacementSparseIdealError
import Bridge.PowerReplacementSparseIdealScale
import Bridge.PowerReplacementSparseTests

/-!
# Exact endpoint hypotheses in terms of ordinary prime ideals

Every test uses the same base-field prime count. We allow an error
proportional to the degree, which is bounded uniformly over all tests.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1420000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 135000
namespace ECPoints.PowerLocal.Replacement.Split
open Filter
open scoped Topology Classical
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Conductor.HaarFinite ECPoints.Exclusion
open Module NumberField Selmer.Support
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (T : PrimeSet) (g : ℕ) {U : Type*} {good : ℕ → Prop}
    (F : BadFields U good) (cutoff : ℝ → ℕ)
    (hb : ∀ q, MarkedData.bad E p q → q ∈ ({p} ∪ T : PrimeSet))
    (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hd : ¬ p.val ∣ Nat.card (residual E p).asGroupHom.range)
    {n P i : ℕ} {L : IntermediateField ℚ QB} {c K X : ℝ}
local notation "S₀" => (Singleton.singleton p ∪ T : PrimeSet)
local notation "D₀" => commonDegree E p g

/-- Only a scalar prime-ideal count is required, with no Galois event. -/
def IdealEstimate (c K X : ℝ) : Prop :=
  ∀ n : ℕ, p.val^(n+1) ≤ g →
  ∀ P : ℕ, 0 < P → (P : ℝ) ≤ X → ¬ hit F (cutoff X) P →
  ∀ i ∈ Intervals.indices X, ∀ t ∈ ({Intervals.a X i, Intervals.b X i} : Finset ℝ),
  ∀ L : IntermediateField ℚ QB, ∀ [NumberField L] [IsGalois ℚ L],
    Tested E p T n P i X L →
    |((Sparse.primeIdeals L t).card : ℝ) - primeMass t| ≤
      finrank ℚ L * (K * (t * Real.exp (-c * Real.sqrt (Real.log t))))

include hb odd hi in
theorem identity_of_ideals {b : ℝ} (hK : 0 ≤ K) (hbc : b < c) :
    ∀ᶠ X : ℝ in atTop, IdealEstimate E p T g F cutoff c K X →
      IdentityEstimate E p T g F cutoff b (Sparse.idealConstant K (S₀).card) X := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), Sparse.ideal_scale (S₀).card hK hbc]
    with X hx abs
  intro h a ha P hp hu safe j hj t ht L _ _ hL
  obtain ⟨ht₀,hl,_⟩ := segment hx hj ht
  obtain ⟨_,_,_,_,hs⟩ := Tested.hypotheses E p T g hb odd hi ha hL
  have raw := h a ha P hp hu safe j hj t ht L hL
  exact le_trans (Sparse.ideal_to_identity L (S₀) hp hu (hs L le_rfl).1 ht₀ raw) (abs t hl)

include hb odd hi in
theorem ideals_of_identity (c : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ X : ℝ in atTop, IdentityEstimate E p T g F cutoff c K X →
      IdealEstimate E p T g F cutoff c (Sparse.idealConstant (3 * K) 0) X := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), Sparse.reverse_scale (S₀).card hK c]
    with X hx abs
  intro h a ha P hp hu safe j hj t ht L _ _ hL
  obtain ⟨ht₀,hl,_⟩ := segment hx hj ht
  obtain ⟨_,_,_,_,hs⟩ := Tested.hypotheses E p T g hb odd hi ha hL
  have raw := h a ha P hp hu safe j hj t ht L hL
  exact (Sparse.identity_to_ideal L (S₀) hp hu (hs L le_rfl).1 ht₀ raw).trans
    (mul_le_mul_of_nonneg_left (abs t hl) (Nat.cast_nonneg _))

end ECPoints.PowerLocal.Replacement.Split

#print axioms ECPoints.PowerLocal.Replacement.Split.identity_of_ideals
#print axioms ECPoints.PowerLocal.Replacement.Split.ideals_of_identity
