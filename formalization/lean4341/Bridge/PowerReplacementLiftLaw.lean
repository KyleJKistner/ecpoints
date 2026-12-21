import Bridge.PowerReplacementLift

/-!
# Rank bounds on actual full inertia generators

For a fixed cyclic subgroup in each selected band the counting law
weights all its generators equally. The exceptional event is still
on the original prime marginal, with failure tested at the full
cyclotomic level. Generator multiplicities cost no extra factor.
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
namespace ArrayData.MarkLift
variable {G : Type} [CommGroup G] {A : ArrayData E p d m} {ℓ : G →* Sampling.Cyclic p (d+1)}
  (R : A.MarkLift ℓ) (D : Orientation) (I : Finset Nat.Primes)

def rank (x : R.Full I) := A.markedRank D I (R.down I x)

variable [Fintype G]

def law (x : R.Full I) : ℚ :=
  A.primeWeight x.1.1 / Fintype.card R.Marks / Fintype.card (Inputs p d (A.domain I x.1.1))

theorem nonnegative (x : R.Full I) : 0 ≤ R.law I x :=
  div_nonneg (div_nonneg (A.prime_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem lift_weight (x : R.Full I) :
    R.law I x = Resample.product R.Extra (A.markedWeight I) (R.separate I x) := by
  change A.primeWeight x.1.1 / Fintype.card R.Marks / Fintype.card (Inputs p d (A.domain I x.1.1)) =
    A.primeWeight x.1.1 / Fintype.card A.Directions / Fintype.card (Inputs p d (A.domain I x.1.1)) /
      Fintype.card R.Extra
  rw [R.marks_card,Nat.cast_mul]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

theorem push (P : A.Marked I → Prop) :
    mass (R.law I) (fun x => P (R.down I x)) = mass (A.markedWeight I) P := by
  have := R.nonempty_extra
  rw [← Resample.first (L := R.Extra) (A.markedWeight I) P]
  unfold mass
  apply Fintype.sum_equiv (R.separate I)
  intro x
  rw [R.lift_weight I x]
  rfl

variable (hI : I ⊆ A.base.kept) (B : ℕ)
  {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)
  (ram : ∀ v, ramified v A.base.seed → v.val ∣ B)
  (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S)
  (detect : ∀ i, Split.Detects E p (R.levels.h i) S (R.levels.band i) F T)

include hI in
theorem prime (P : A.PrimeRow → Prop) :
    mass (R.law I) (fun x => P x.1.1) = mass A.primeWeight P :=
  (R.push I (fun y => P y.1.1)).trans (A.marked_prime I hI P)

include hI in
theorem total : (∑ x, R.law I x) = ∑ q, A.primeWeight q := by
  simpa [mass] using R.prime I hI (fun _ => True)

include hI in
theorem formula (x : R.Full I) :
    R.law I x = A.primeWeight x.1.1 / Fintype.card R.Marks /
      (((p.val^(d+1))^(m+I.card) : ℕ) : ℚ) := by
  have e : Fintype.card (Inputs p d (A.domain I x.1.1)) = (p.val^(d+1))^(m+I.card) :=
    A.label_count I hI (R.down I x).1
  rw [law,e]

include hI ram odd hi covers detect in
theorem product (r : ℕ) :
    mass (R.law I) (fun x => r ≤ R.rank D I x) ≤
      mass A.primeWeight (A.screen B F T) +
      (A.multiplier I + 11/2) * (∑ q, A.primeWeight q) / 2^r := by
  unfold rank
  rw [R.push I (fun y => r ≤ A.markedRank D I y)]
  exact R.levels.marked_product D F T odd hi S covers detect I hI B ram r

include hI ram odd hi covers detect in
theorem tail (room : A.base.load I ≤ A.credit) (r : ℕ) :
    mass (R.law I) (fun x => r ≤ R.rank D I x) ≤
      mass A.primeWeight (A.screen B F T) +
      (13/2) * (∑ q, A.primeWeight q) / 2^r := by
  apply (R.product D I hI B F T ram odd hi S covers detect r).trans
  have small := A.sufficient I room
  exact add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [small]) A.total_pos.le) (by positivity)) _

include hI ram odd hi covers detect in
theorem fraction (unif : A.Counting) (r : ℕ) :
    rate (fun x => r ≤ R.rank D I x) ≤
      rate (A.screen B F T) + (A.multiplier I + 11/2) / 2^r := by
  have e (x : R.Full I) :
      R.law I x = 1 / Fintype.card R.Marks /
      (((p.val^(d+1))^(m+I.card) : ℕ) : ℚ) := by rw [R.formula I hI,A.one unif]
  have h := R.product D I hI B F T ram odd hi S covers detect r
  rw [scale _ _ _ e,scale _ _ _ (A.one unif),R.total I hI] at h
  apply le_of_mul_le_mul_left _ A.total_pos
  rw [mul_add,← mul_div_assoc,mul_comm _ (A.multiplier I + 11/2)]
  exact h

end ArrayData.MarkLift
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.push
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.product
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.tail
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.fraction
