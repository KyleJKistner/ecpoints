import Bridge.PowerReplacementSplitDegree
import Bridge.PowerThinSiteLaw
import Bridge.PowerThinPlacement

/-!
# One rational Chebotarev estimate for the coprime image case

The fixed bound on the degree is independent of the exposure, of the
quotient map and even of the group structure at the given order.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 140000
namespace ECPoints.PowerLocal.Replacement
open Filter
open scoped Topology Classical
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Conductor.HaarFinite ECPoints.Exclusion
open Module NumberField Selmer.Support
namespace Split
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (T : PrimeSet) (g : ℕ) {U : Type*} {good : ℕ → Prop}
  (F : BadFields U good) (cut : ℝ → ℕ)

/-- The family of fields tested for one support and inertia height. -/
def field_counts (n D P : ℕ) (t err : ℝ) : Prop :=
  ∀ L : IntermediateField ℚ QB, ∀ [NumberField L] [IsGalois ℚ L],
    finrank ℚ L ≤ D →
    (∀ J : IntermediateField ℚ QB, J ≤ L → finrank ℚ J = 2 → J ≤ lower E p n) →
    (∀ J : IntermediateField ℚ QB, ∀ [NumberField J], J ≤ L →
      Discriminant.radical T J ∣ P ∧
      (discr J).natAbs ≤ (D.factorial * ∏ q ∈ T, q.val)^D *
        (Discriminant.radical T J)^D) →
    ∀ R : Gal(L/ℚ) → Prop, Stable R → PrimeError L R t err

/-- The number of the fixed exclusions is included in the error allowance. -/
def estimate (c K X : ℝ) : Prop :=
  ∀ n : ℕ, p.val^(n+1) ≤ g →
  ∀ P : ℕ, 0 < P → (P : ℝ) ≤ X → ¬hit F (cut X) P →
  ∀ t : ℝ, Selected.lower X ≤ t → t ≤ X →
    ∃ err : ℝ, err + ({p} ∪ T : PrimeSet).card ≤ K * Tame.Thin.allowance c X t ∧
      field_counts E p ({p} ∪ T) n (commonDegree E p g) P t err

variable (hb : ∀ q, MarkedData.bad E p q → q ∈ ({p} ∪ T : PrimeSet))
  (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  {c K X : ℝ}

theorem segment (hx : 1 < X) {i : ℕ} (hi' : i ∈ Intervals.indices X)
    {t : ℝ} (ht : t ∈ ({Intervals.a X i, Intervals.b X i} : Finset ℝ)) :
    0 ≤ t ∧ Selected.lower X ≤ t ∧ t ≤ X := by
  obtain ⟨hl,ho,h,hb'⟩ := endpoints hx hi'
  have ha := (zero_lt_one.trans ho).le
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact ⟨ha,hl,h.trans hb'⟩
  · exact ⟨ha.trans h,hl.trans h,hb'⟩

include hb odd hi in
theorem counts_of_estimate (hx : 1 < X) (h : estimate E p T g F cut c K X) :
    PrimeCountBounds F (cut X) T X E p g c ((commonDegree E p g : ℝ) * K) := by
  intro i hi' _ n hn P hp hu safe L hL t ht
  obtain ⟨ht₀,hl,ht'⟩ := segment hx hi' ht
  have nothit : ¬hit F (cut X) P := by
    rintro ⟨u,hu',hd,hdv⟩
    exact safe u hu' hd hdv
  obtain ⟨err,he,u⟩ := h n hn P hp hu nothit t hl ht'
  have hd := (common_degree E p n odd hi hn).2.1
  apply (uniform_cumulative E p n odd hd T hb ht₀ u hL).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

end Split
end ECPoints.PowerLocal.Replacement
#print axioms ECPoints.PowerLocal.Replacement.Split.counts_of_estimate
