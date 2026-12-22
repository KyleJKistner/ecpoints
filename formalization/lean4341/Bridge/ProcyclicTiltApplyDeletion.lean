import Bridge.ProcyclicTiltFourierEstimate
import Bridge.CommonHistoryCover

/-!
# Logarithmic cost of omitting the primes dividing the original conductor
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application
open Filter Finset
open scoped Topology Classical



open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier
open ECPoints.Exclusion ECPoints.PowerLocal.Conditioning
open ECPoints.Curve.Record (Cycle UnramClass classes)
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000


variable (S : PrimeSet) (P : ℕ)

def omitSet : PrimeSet := S ∪ P.primeFactors.subtype Nat.Prime

theorem mem_omit {q : Nat.Primes} (pos : 0 < P) :
    q ∈ omitSet S P ↔ q ∈ S ∨ q.val ∣ P := by
  unfold omitSet
  apply Finset.mem_union.trans
  apply or_congr Iff.rfl
  apply Finset.mem_subtype.trans
  exact ⟨Nat.dvd_of_mem_primeFactors,fun h => Nat.mem_primeFactors.mpr ⟨q.property,h,pos.ne'⟩⟩

theorem omitted {X : ℝ} (hx : 1 ≤ Real.log X) (pos : 0 < P) (cap : (P : ℝ) ≤ X^2) :
    ((omitSet S P).card : ℝ) ≤ TrialBudget.charge S * Real.log X :=
  TrialBudget.exposed S hx _ pos cap (fun _ => (mem_omit S P pos).mp)

theorem clean {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
    {T : PrimeSet} {ξ : GQ →* Sampling.Cyclic p (d+1)} {z : Fin m → Cycle E p}
    (pos : 0 < P) (h : Modes.Supported E p d T ξ z S P) :
    Fourier.Clean E p d T ξ z (omitSet S P) := by
  intro q hq
  rw [mem_omit S P pos,not_or] at hq
  exact h q hq.1 hq.2

variable {G : Type} [Fintype G]

theorem delete (s : Finset (Nat.Primes × G)) :
    |(s.card : ℝ) - (s.filter (fun x => x.1 ∉ S)).card| ≤
      S.card * (Nat.card G : ℝ) := by
  let t := (S ×ˢ (univ : Finset G))
  have he : s.filter (fun x => x.1 ∉ S) = s \ t := by
    ext x
    refine Finset.mem_filter.trans (Iff.trans ?_ Finset.mem_sdiff.symm)
    refine and_congr Iff.rfl (not_congr ?_)
    exact (mem_product.trans (and_iff_left (mem_univ _))).symm
  have h := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_inter s t)
  rw [Nat.cast_add] at h
  rw [he,← h,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg _),Nat.card_eq_fintype_card]
  rw [← Nat.cast_mul]
  apply Nat.cast_le.mpr
  exact (card_le_card inter_subset_right).trans (le_of_eq (by rw [card_product,card_univ]))

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.mem_omit
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.omitted
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.clean
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.delete
