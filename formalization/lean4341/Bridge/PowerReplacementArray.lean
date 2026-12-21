import Bridge.PowerReplacementOneMask

/-!
# The rank bound before conditioning on effectiveness

Sum over all possible effectiveness masks in one weighted prime array.
The error terms are one event on the prime marginal, one event on the
product of Bernoulli variables, and the geometric rank tail.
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

namespace ArrayData
variable (A : ArrayData E p d m) (D : Orientation)

theorem joint_partition (P : A.Raw → Prop) :
    mass A.joint P =
      ∑ s, mass (A.conditioned s) (fun x => P x.val) := by
  unfold mass
  rw [← (Equiv.sigmaFiberEquiv A.mask).sum_comp,Fintype.sum_sigma]
  rfl

theorem joint_sum :
    (∑ x, A.joint x) = ∑ s, ∑ x, A.conditioned s x := by
  simpa [mass] using A.joint_partition (fun _ => True)

theorem pattern_mass (H : Finset (Fin m) → Prop) :
    mass A.joint (fun x => H (A.mask x)) = (∑ q, A.primeWeight q) * mass A.probability H := by
  change mass A.joint (H ∘ A.mask) = _
  rw [← A.total_core]
  rw [Resample.regroup A.joint A.mask H]
  unfold mass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : H s
  · rw [ite_eq_left h,ite_eq_left h]
    exact A.mask_mass s A.coreWeight
  · simp [h]

theorem probability_total : (∑ s, A.probability s) = 1 := by
  have h := A.pattern_mass (fun _ => True)
  simp only [mass,ite_true,A.total_joint] at h
  exact mul_left_cancel₀ A.total_pos.ne' (h.symm.trans (mul_one _).symm)

variable {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)

theorem common_mass :
    mass A.joint (fun x => A.rare F T (A.core x).1) =
      mass A.primeWeight (A.rare F T) :=
  (A.joint_first (fun y => A.rare F T y.1)).trans (A.first _)

variable (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S)
  (keep : Finset (Fin m) → Prop)
  (detect : ∀ s, keep s → ∀ i ∈ s, Split.Detects E p (A.panel i).n S (A.panel i).band F T)

include odd hi covers detect in
theorem array_kept {u δ : ℚ}
    (window : ∀ s, keep s → Window u δ (c₃ E p) (s.card + A.base.hits.card) s.card)
    (small : 1580*δ ≤ 337*u) (r : ℕ) :
    mass A.joint (fun x => keep (A.mask x) ∧ r ≤ A.rawRank D x) ≤
      mass A.primeWeight (A.rare F T) + (13/2) * (∑ q, A.primeWeight q) / 2^r := by
  rw [← A.common_mass F T,← A.total_joint,A.joint_partition,A.joint_partition,A.joint_sum,
    Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h : keep s
  · have hk (x : A.On s) : keep (A.mask x.val) := by rw [x.property]; exact h
    simp only [hk,true_and]
    exact A.tail_conditioned D s F T odd hi S covers (detect s h) (window s h) small r
  · have hk (x : A.On s) : ¬keep (A.mask x.val) := by rw [x.property]; exact h
    have zero : mass (A.conditioned s)
        (fun x => keep (A.mask x.val) ∧ r ≤ A.rawRank D x.val) = 0 := by simp [mass,hk]
    rw [zero]
    have hsum : 0 ≤ ∑ x, A.conditioned s x :=
      Finset.sum_nonneg fun x _ => A.conditioned_nonneg s x
    exact add_nonneg (mass_nonneg (A.conditioned_nonneg s) _) (by positivity)

include odd hi covers detect in
theorem array_bound {u δ : ℚ}
    (window : ∀ s, keep s → Window u δ (c₃ E p) (s.card + A.base.hits.card) s.card)
    (small : 1580*δ ≤ 337*u) (r : ℕ) :
    mass A.joint (fun x => r ≤ A.rawRank D x) ≤
      (∑ q, A.primeWeight q) * mass A.probability (fun s => ¬keep s) +
      (mass A.primeWeight (A.rare F T) + (13/2) * (∑ q, A.primeWeight q) / 2^r) := by
  rw [← A.pattern_mass (fun s => ¬keep s)]
  refine le_trans ?_ (add_le_add_right
    (A.array_kept D F T odd hi S covers keep detect window small r) _)
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have nn := A.joint_nonneg x
  by_cases k : keep (A.mask x) <;> by_cases h : r ≤ A.rawRank D x <;> simp [k,h,nn]

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.probability_total
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.array_kept
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.array_bound
