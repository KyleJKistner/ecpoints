import Bridge.PowerAssignedPlan
import Bridge.PowerResamplePlan

/-!
# Marked rank tightness by resampling retained arrays

The original probability measure is the one on fields of conductor
at most X. Row weights are in those units. For a fixed requested
accuracy, both the moment bound and the base must be uniform in X.
They can change with the requested accuracy.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000

namespace ECPoints.Conductor.Primitive
open ECPoints.Statement ECPoints.Resample ECPoints.Global.RelativeVariety
open Selmer.Support Filter HaarFinite
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] (hG : IsPGroup p.val G)
  (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (X : ℝ)

def rankOfMark (φ : MarkedExt G) := profileDim E p k (profileOf E p k (ℓ.comp φ.1))

structure MarkedRankPlan (r C : ℚ) (ε : ℝ) where
  model : RankModel
  R : MarkedExt G → Prop
  plan : Plan model (unitMass (MarkedSpace G X)) (fun φ => rankOfMark E p k ℓ φ.1)
    (fun φ => R φ.1)
  budget : model.moment r ≤ C
  loss : uniformProb (MarkedSpace G X) R + (plan.loss : ℝ) < ε

variable {E p k ℓ X} {r C : ℚ} {ε : ℝ}

include odd hG in
theorem MarkedRankPlan.tail (A : MarkedRankPlan E p k ℓ X r C ε) (hr : 1 < r) (n : ℕ) :
    uniformProb (MarkedSpace G X) (fun φ => n ≤ rankOfMark E p k ℓ φ) <
      (C : ℝ) / (r : ℝ)^n + ε := by
  have hf := markedSpace_finite (Patching.marked_kw p odd hG) X
  let := hf.fintype
  have cmp := A.plan.tail (unit_total hf) hr.le n
  have le := div_le_div_of_nonneg_right A.budget (pow_nonneg (zero_le_one.trans hr.le) n)
  have bd : mass (unitMass (MarkedSpace G X)) (fun φ => n ≤ rankOfMark E p k ℓ φ.1) ≤
      C / r^n + (mass (unitMass (MarkedSpace G X)) (fun φ => A.R φ.1) + A.plan.loss) := by
    linarith only [cmp,le]
  have loss := A.loss
  rw [unit_event hf] at loss ⊢
  have bound := (Rat.cast_le (K := ℝ)).mpr bd
  rw [Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_add] at bound
  exact bound.trans_lt (by gcongr)

variable (E p k ℓ)

def ResampledCounts : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r C : ℚ, 1 < r ∧
    ∀ᶠ X : ℝ in atTop, Nonempty (MarkedRankPlan E p k ℓ X r C ε)

include hi hG in
theorem tight_of_resampled (h : ResampledCounts E p k ℓ) :
    TightAt ℓ (family E p k odd ℓ) := by
  intro ε hε
  change ∃ D : ℕ, ∀ᶠ X : ℝ in atTop,
    uniformProb (MarkedSpace G X) (fun φ => D < dimension ℓ (family E p k odd ℓ) φ) < ε
  simp_rw [dimension_profile E p k odd hi]
  obtain ⟨r,C,hr,hX⟩ := h (ε/2) (half_pos hε)
  have hr' : 1 < (r : ℝ) := by exact_mod_cast hr
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((C : ℝ) / (ε/2)) hr'
  have hs : (C : ℝ) / (r : ℝ)^(n+1) < ε/2 := by
    have hp : 0 < (r : ℝ) := zero_lt_one.trans hr'
    rw [div_lt_iff₀ (pow_pos hp _),mul_comm]
    exact (div_lt_iff₀ (half_pos hε)).mp
      (hn.trans_le (pow_le_pow_right₀ hr'.le (Nat.le_succ n)))
  refine ⟨n,?_⟩
  filter_upwards [hX] with X hx
  exact (hx.some.tail odd hG hr (n+1)).trans (by linarith only [hs])

end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.MarkedRankPlan.tail
#print axioms ECPoints.Conductor.Primitive.tight_of_resampled
