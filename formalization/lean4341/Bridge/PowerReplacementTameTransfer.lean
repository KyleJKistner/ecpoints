import Bridge.PowerReplacementTameLaw

/-!
# Rank estimates on the table of actual tame label choices

This is the conditional table after replacing designated Frobenius
values by independent ones. It states the rational weighted and real
uniform estimates in the same event syntax as the counting argument.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support
open Assignment (Inputs)
open ECPoints.Conductor ECPoints.Conductor.HaarFinite

namespace ArrayData.MarkLift
variable {G : Type} [CommGroup G] {A : ArrayData E p d m} {ℓ : G →* Sampling.Cyclic p (d+1)}
  (R : A.MarkLift ℓ) (I : Finset Nat.Primes)
variable [Fintype G] (X : PrimeSet) (away : R.Avoids X)
variable (hI : I ⊆ A.base.kept) (B : ℕ)
  {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)
  (ram : ∀ v, ramified v A.base.seed → v.val ∣ B)
  (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S)
  (detect : ∀ i, Split.Detects E p (R.levels.h i) S (R.levels.band i) F T)

def drawRank (away : R.Avoids X) (x : R.Draw I X) :=
  A.markedRank Orientation.conductor I (R.table I X away x)

include hI ram odd hi covers detect in
theorem draw_product (r : ℕ) :
    mass (R.drawLaw I X) (fun x => r ≤ R.drawRank I X away x) ≤
      mass A.primeWeight (A.screen B F T) +
      (A.multiplier I + 11/2) * (∑ q, A.primeWeight q) / 2^r :=
  (R.draw_mass I X away (fun y => r ≤ R.rank Orientation.conductor I y)).le.trans
    (R.product Orientation.conductor I hI B F T ram odd hi S covers detect r)

open Conditioning

theorem prob_rate {Ω : Type} [Fintype Ω] (P : Ω → Prop) : prob P = (rate P : ℝ) := by
  simp only [prob,rate,Nat.card_eq_fintype_card,Rat.cast_div,Rat.cast_natCast]

include hI ram odd hi covers detect in
theorem draw_prob (unif : A.Counting) (r : ℕ) :
    prob (fun x => r ≤ R.drawRank I X away x) ≤
      prob (A.screen B F T) + ((A.multiplier I : ℝ) + 11/2) / 2^r := by
  have e := prob_equiv (R.toFull I X away) (fun y => r ≤ R.rank Orientation.conductor I y)
  have h := R.fraction Orientation.conductor I hI B F T ram odd hi S covers detect unif r
  apply e.le.trans
  rw [prob_rate,prob_rate]
  have cast := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at cast
  exact cast

include hI ram odd hi covers detect in
theorem draw_tail (unif : A.Counting) (room : A.base.load I ≤ A.credit) (r : ℕ) :
    prob (fun x => r ≤ R.drawRank I X away x) ≤
      prob (A.screen B F T) + (13/2) / 2^r := by
  have h : (A.multiplier I : ℝ) ≤ 1 := by exact_mod_cast A.sufficient I room
  exact (R.draw_prob I X away hI B F T ram odd hi S covers detect unif r).trans
    (add_le_add_right (div_le_div_of_nonneg_right (by linarith only [h]) (by positivity)) _)

end ArrayData.MarkLift
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.draw_product
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.draw_prob
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.draw_tail
