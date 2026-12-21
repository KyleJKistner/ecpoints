import Bridge.PowerReplacementSplitCount

/-!
# One bounded-field estimate for both complete-splitting counts

The lower field is fixed and its support outside S is empty. For a
candidate, use relative p-power degree to descend quadratic subfields.
Recompute the discriminant bound at the common degree ceiling directly
from the support bound, with no comparison of factorial expressions.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.PowerLocal.Replacement.Split
open Filter
open scoped Topology Classical
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Module NumberField IntermediateField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (n : ℕ)
    (S : PrimeSet) (covers : ∀ q, MarkedData.bad E p q → q ∈ S)
    (odd : 3 ≤ p.val) {D P : ℕ} (hD : finrank ℚ (lower E p n) * p.val ^ 2 ≤ D)
    {L : IntermediateField ℚ QB}

include odd in
theorem Candidate.absolute_quadratic (hL : Candidate E p n S P L)
    {J : IntermediateField ℚ QB} (le : J ≤ L) (hd : finrank ℚ J = 2) :
    J ≤ lower E p n := by
  have h := over_mul (bot_le : (⊥ : IntermediateField ℚ QB) ≤ J)
  rw [IntermediateField.finrank_bot,one_mul] at h
  exact hL.descent (bot_le : (⊥ : IntermediateField ℚ QB) ≤ lower E p n)
    bot_le le (by rw [h,hd]; exact Nat.not_dvd_of_pos_of_lt (by decide) odd)

include covers odd hD in
theorem split_hypotheses (hL : L = lower E p n ∨ Candidate E p n S P L) :
    NumberField L ∧ IsGalois ℚ L ∧ finrank ℚ L ≤ D ∧
    (∀ J : IntermediateField ℚ QB, J ≤ L → finrank ℚ J = 2 → J ≤ lower E p n) ∧
    (∀ J : IntermediateField ℚ QB, ∀ [NumberField J], J ≤ L →
      Discriminant.radical S J ∣ P ∧
      (discr J).natAbs ≤ (D.factorial * ∏ q ∈ S, q.val)^D * (Discriminant.radical S J)^D) := by
  rcases hL with rfl | hL
  · obtain ⟨num,gal⟩ := lower_galois E p n
    have hd : finrank ℚ (lower E p n) ≤ D :=
      (Nat.le_mul_of_pos_right _ (pow_pos p.property.pos 2)).trans hD
    refine ⟨num,gal,hd,fun _ le _ => le,?_⟩
    intro J _ le
    apply Discriminant.subfield S J (lower E p n) (IntermediateField.inclusion le) hd
    intro q hq _
    obtain ⟨ne,hg⟩ := Pivot.covers_good E p (fun h => hq (covers q h))
    exact Pivot.linear_unram E p n ne hg
  · let _ := hL.number
    have hd : finrank ℚ L ≤ D := hL.degree.trans_le hD
    refine ⟨hL.number,hL.galois,hd,fun _ le =>
      Candidate.absolute_quadratic E p n S odd hL le,?_⟩
    intro J _ le
    exact ⟨(hL.support J le).1,Discriminant.radical_bound S J
      ((LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
        (IntermediateField.inclusion le).injective).trans hd)⟩

include odd hD in
theorem uniform_cumulative (T : PrimeSet)
    (cov : ∀ q, MarkedData.bad E p q → q ∈ ({p} ∪ T : PrimeSet))
    {t err : ℝ} (ht : 0 ≤ t)
    (h : ∀ K : IntermediateField ℚ QB, ∀ [NumberField K] [IsGalois ℚ K],
      finrank ℚ K ≤ D →
      (∀ J : IntermediateField ℚ QB, J ≤ K → finrank ℚ J = 2 → J ≤ lower E p n) →
      (∀ J : IntermediateField ℚ QB, ∀ [NumberField J], J ≤ K →
        Discriminant.radical ({p} ∪ T) J ∣ P ∧
        (discr J).natAbs ≤ (D.factorial * ∏ q ∈ ({p} ∪ T : PrimeSet), q.val)^D *
          (Discriminant.radical ({p} ∪ T) J)^D) →
      ∀ R : Gal(K/ℚ) → Prop, Stable R → PrimeError K R t err)
    (hL : L = lower E p n ∨ Candidate E p n ({p} ∪ T) P L) :
    |cumulative p T L t - primeMass t| ≤
      (D : ℝ) * (err + ({p} ∪ T : PrimeSet).card) := by
  obtain ⟨_,_,hd,hq,hs⟩ := split_hypotheses E p n _ cov odd hD hL
  exact cumulative_error p T L ht hd (h L hd hq hs _ (identity_stable L))

end ECPoints.PowerLocal.Replacement.Split

#print axioms ECPoints.PowerLocal.Replacement.Split.Candidate.absolute_quadratic
#print axioms ECPoints.PowerLocal.Replacement.Split.split_hypotheses
#print axioms ECPoints.PowerLocal.Replacement.Split.uniform_cumulative
