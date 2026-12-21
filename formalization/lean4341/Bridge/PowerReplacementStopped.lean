import Bridge.PowerReplacementArray

/-!
# A rank moment without a lower cut on the number of effective positions

We keep the entire term (1/3)^m 2^r in the stopped estimate. Here
r is the actual rank of the base assignment. No budget, window or
independence of the old classes is required.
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


namespace Assignment
variable (B : Assignment E p d)

def rank := finrank (ZMod p) (B.space ∅)

end Assignment

namespace Batch
variable (B : Batch E p d m)

theorem start : B.draw.height 0 = B.base.rank := by
  have h : B.draw.current 0 = B.base.space ∅ :=
    Assignment.same_space _ _ _ _ (Assignment.match_of_table _ _ _ _ B.initial)
  rw [Draw.height,h]
  rfl

end Batch

namespace Experiment
variable {Ω Γ : Type} [Fintype Ω] {P : Experiment E p d m Ω Γ}

theorem Checked.stopped (L : P.Checked) (odd : 3 ≤ p.val)
    (hi : (residual E p).IsIrreducible) (r : ℕ) (initial : ∀ x, P.level 0 x ≤ r) :
    (∑ x, OneClass.potential P.μ P.rank (P.alive m) x) ≤
      ((1/3)^m * 2^r + 11/2) * P.weight := by
  have hq : 3 ≤ (Fintype.card (ZMod p) : ℚ) := by
    rw [ZMod.card]
    exact_mod_cast odd
  let := P.finiteStates
  have ht : P.level m = P.rank := funext P.terminal
  rw [← ht]
  refine OneClass.stopped_le hq P.nonneg P.history P.level P.alive m r initial ?_ le_rfl
  intro i il y
  have h := L.law odd hi i il y
  dsimp only at h
  rw [Finset.filter_congr_decidable Finset.univ (fun ω => P.history i ω = y) _]
  rcases h with killed | c
  · exact Or.inl killed
  · exact WideCell.dominated odd c.some

end Experiment

section Moment
variable {Ω : Type} [Fintype Ω] (μ : Ω → ℚ) (height : Ω → ℕ) (bad : Ω → Prop)

def moment : ℚ := ∑ x, OneClass.potential μ height (fun y => ¬bad y) x

theorem moment_anti (pos : ∀ x, 0 ≤ μ x) {small large : Ω → Prop}
    (le : ∀ x, small x → large x) :
    moment μ height large ≤ moment μ height small := by
  apply Finset.sum_le_sum
  intro x _
  by_cases h : large x
  · simp only [OneClass.potential,h,not_true_eq_false,ite_false]
    split
    · exact mul_nonneg (pos x) (by positivity)
    · exact le_rfl
  · simp [OneClass.potential,h,mt (le x) h]

theorem moment_tail (pos : ∀ x, 0 ≤ μ x) (r : ℕ) :
    mass μ (fun x => r ≤ height x) ≤ mass μ bad + moment μ height bad / 2^r := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity),mass,mass,← Finset.sum_sub_distrib,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : bad x
  · simp only [h,ite_true,OneClass.potential,not_true_eq_false,ite_false]
    split
    · simp
    · exact mul_nonpos_of_nonpos_of_nonneg (by simpa using neg_nonpos.mpr (pos x))
        (by positivity)
  · simp only [h,ite_false,sub_zero,OneClass.potential,not_false_eq_true,ite_true]
    split
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ‹_›) (pos x)
    · rw [zero_mul]
      exact mul_nonneg (pos x) (by positivity)

end Moment

namespace Strip
variable {X : Fin m → Type} [∀ i, Fintype (X i)] (B : Strip E p d m X)
variable {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)
  (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S) (n : Fin m → ℕ)
  (I : Fin m → Split.Band)
  (read : ∀ i, (I i).Reads (Split.lower E p (n i)) (B.intervals.prime i) (B.w i))
  (detect : ∀ i, Split.Detects E p (n i) S (I i) F T)

include odd hi covers read detect in
theorem stopped :
    moment (weight B.w) (fun y => (B.batch y).assignment.rank)
      (F.exceptional B.prior T) ≤
      ((1/3)^m * 2^B.base.rank + 11/2) * (∑ y, weight B.w y) := by
  have h := B.intervals.checked.stopped odd hi B.base.rank fun y => (B.batch y).start.le
  have he : B.intervals.model.alive m = fun y => ¬B.intervals.failed y := by
    funext y
    change (∀ i : Fin m, i.val < m → B.intervals.test i y) =
      (¬∃ i : Fin m, ¬B.intervals.test i y)
    simp only [Fin.isLt,true_implies,not_exists,not_not]
  rw [he] at h
  exact (moment_anti _ _ B.intervals.model.nonneg (B.charge F T odd hi S covers n I read detect)).trans h

end Strip

namespace ArrayData
variable (A : ArrayData E p d m) (D : Orientation)
variable {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)
  (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S)
  (detect : ∀ i, Split.Detects E p (A.panel i).n S (A.panel i).band F T)

include odd hi covers detect in
theorem stopped :
    moment (A.measure D) (A.rank D) (F.exceptional (A.strip D).prior T) ≤
    ((1/3)^m * 2^A.base.rank + 11/2) * (∑ q, A.primeWeight q) := by
  rw [← A.total_marked D]
  exact (A.strip D).stopped F T odd hi S covers (fun i => (A.panel i).n)
    (fun i => (A.panel i).band) (A.reads D) detect

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Experiment.Checked.stopped
#print axioms ECPoints.PowerLocal.Replacement.moment_tail
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.stopped
