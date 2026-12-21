import Bridge.PowerReplacementOutside

/-!
# Exact cost of averaging over the base labels

For a randomized active site v the cost multiplier is
1 + (2^width(v) − 1) · |inertia(v)| / p^(d+1).
At every other randomized site it is one, including bad sites.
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
variable (B : Assignment E p d) (I : Finset Nat.Primes)

def chance (v : Nat.Primes) : ℚ :=
  if v ∈ active E p B.seed then
    (Nat.card (inertiaImage p d B.seed v) : ℚ) / (p.val : ℚ)^(d+1)
  else 0

def price (v : Nat.Primes) : ℚ :=
  1 + (2^width E p v - 1) * B.chance v

def prediction : ℚ := B.fixedPart I * ∏ v ∈ I, B.price v

variable (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)

include odd in
theorem local_count (v : Nat.Primes) (h : v ∈ active E p B.seed) :
    Fintype.card {t // B.testLabel v t} = Nat.card (inertiaImage p d B.seed v) := by
  obtain ⟨D⟩ := exists_presentation E p d B.seed odd B.lc
  obtain ⟨j,_,hj,card⟩ := D.active_order v h
  have he (t : Sampling.Cyclic p (d+1)) :
      B.testLabel v t ↔ Sampling.Effective p (d+1) j t := by
    rw [testLabel,and_iff_right h,card]
    exact power_value p d hj t
  let e : {t // B.testLabel v t} ≃
      {t : Sampling.Cyclic p (d+1) // Sampling.Effective p (d+1) j t} :=
    Equiv.subtypeEquivRight he
  rw [← Nat.card_eq_fintype_card,Nat.card_congr e,Sampling.effective_card p _ _ hj,card]

include odd in
theorem cost_sum (v : Nat.Primes) :
    (∑ t, B.cost v t) = Fintype.card (Sampling.Cyclic p (d+1)) * B.price v := by
  by_cases h : v ∈ active E p B.seed
  · have split (t : Sampling.Cyclic p (d+1)) :
        B.cost v t = 1 + if B.testLabel v t then (2:ℚ)^width E p v - 1 else 0 := by
      by_cases hv : B.testLabel v t <;> simp [cost,hv]
    simp only [split,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
      nsmul_eq_mul,mul_one,Finset.card_univ,← Fintype.card_subtype,B.local_count odd v h]
    rw [price,chance,ite_eq_left h,← Nat.card_eq_fintype_card,Sampling.cyclic_card,Nat.cast_pow]
    have hn : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
    field_simp
  · simp [cost,testLabel,h,price,chance]

include odd in
theorem prices :
    (∑ z : Inputs p d I, ∏ v : ↥I, B.cost v.val (z v)) =
      Fintype.card (Inputs p d I) * ∏ v ∈ I, B.price v := by
  rw [← Fintype.prod_sum (fun v : ↥I => B.cost v.val)]
  simp only [B.cost_sum odd,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_coe,Finset.prod_coe_sort]
  unfold Inputs
  rw [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow]

include odd hi in
theorem rank_sum :
    (∑ z : Inputs p d I, (2:ℚ)^(B.vary I z).rank) ≤
      Fintype.card (Inputs p d I) * B.prediction I := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun z _ => B.rank_cost I z odd hi
  rw [← Finset.mul_sum,B.prices I odd,mul_left_comm] at h
  exact h

end Assignment
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Assignment.local_count
#print axioms ECPoints.PowerLocal.Replacement.Assignment.prices
#print axioms ECPoints.PowerLocal.Replacement.Assignment.rank_sum
