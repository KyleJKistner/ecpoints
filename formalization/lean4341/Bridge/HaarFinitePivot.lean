import Bridge.HaarFiniteBothCounts
import Bridge.HaarFiniteSmallEvents

/-!
# A selected prime of width zero and prescribed inertia

This uses positive density at width zero, without any lower bound on
the width-one density, even for the prime-to-p residual image case.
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
    {C : Subgroup G} (hC : C ∈ cyclicSubgroups G)
    {n : ℕ} (order : Nat.card C = p.val^(n+1))

open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
attribute [local instance] isGalois_fixedField

def pivotAt (C : Subgroup G) (X : ℝ) (φ : MarkedExt G) (q : Nat.Primes) : Prop :=
  q ∉ ({p} ∪ T : PrimeSet) ∧ (Intervals.selected X q ∧ MarkedData.width E p q = 0) ∧
    Marked.inertiaImage (galEquiv φ) q = C

def noPivot (C : Subgroup G) (X : ℝ) (φ : ↥(MarkedSpace G X)) : Prop :=
  ¬ ∃ q, pivotAt E p T C X φ.val q

omit [Nontrivial G] in
theorem number_zero (C : Subgroup G) (X : ℝ) (φ : ↥(MarkedSpace G X))
    (h : noPivot E p T C X φ) : chosenNumber E p T C 0 X φ.val = 0 := by
  have e : IsEmpty (Subtype (pivotAt E p T C X φ.val)) :=
    ⟨fun q => h ⟨q.val,q.property⟩⟩
  change (Nat.card (Subtype (pivotAt E p T C X φ.val)) : ℝ) = 0
  rw [Nat.card_of_isEmpty,Nat.cast_zero]

include hp hG hC order in
theorem missing_pivot (hi : (residual E p).IsIrreducible) :
    rare (noPivot E p T C) := by
  have h₀ : 0 < 19 * rate E p n 0 / 20 :=
    div_pos (mul_pos (by norm_num) (rate_zero_pos E p hp hi n)) (by norm_num)
  have h := chosen_count E p T hp hG hC order 0 h₀
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun X => by
    have : Finite (Characters G X) := finite_characters p hp hG X
    exact Finite.of_injective _ (markedEquiv p hp hG X).injective
  unfold rare
  refine squeeze_zero (fun _ => prob_nonneg _) (fun X => prob_le_of_imp (fun φ hφ => ?_)) h
  rw [number_zero E p T C X φ hφ,zero_div,zero_sub,abs_neg]
  exact le_abs_self _

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.missing_pivot
