import Bridge.PowerReplacementProfiles

/-!
# The profile product bound with arbitrary outside labels

The only exceptional charge is on the prime marginal. No lower
count of successful selected labels, or upper count of successful
base labels, is required.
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
variable (I : Finset Nat.Primes)
open Assignment (Inputs)

def multiplier := A.reduction * A.base.prediction I

variable (B : ℕ)
  {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)
  (ram : ∀ v, ramified v A.base.seed → v.val ∣ B)
  (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S)
  (detect : ∀ i, Split.Detects E p (A.panel i).n S (A.panel i).band F T)

include odd hi covers detect ram in
theorem profile_moment :
    moment (A.law I) (A.profileRank D I) (fun x => A.screen B F T (A.read I x)) ≤
      (A.multiplier I + 11/2) * (∑ q, A.primeWeight q) := by
  have hn : 0 < (Fintype.card (Inputs p d I) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [A.law_moment,div_le_iff₀ hn]
  apply (Finset.sum_le_sum (s := Finset.univ)
    fun z _ => A.moment_fixed D I B F T ram odd hi S covers detect z).trans
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left (A.base.rank_sum I odd hi) A.reduction_nonneg
  have h₂ := mul_le_mul_of_nonneg_right
    (add_le_add_left h₁ ((Fintype.card (Inputs p d I) : ℚ) * (11/2))) A.total_pos.le
  exact h₂.trans_eq (by unfold multiplier; ring)

include odd hi covers detect ram in
theorem profile_product (r : ℕ) :
    mass (A.law I) (fun x => r ≤ A.profileRank D I x) ≤
      mass A.primeWeight (A.screen B F T) +
      (A.multiplier I + 11/2) * (∑ q, A.primeWeight q) / 2^r := by
  rw [← A.law_prime I]
  exact (moment_tail _ _ _ (A.law_nonneg I) r).trans (add_le_add_right
    (div_le_div_of_nonneg_right (A.profile_moment D I B F T ram odd hi S covers detect)
      (by positivity)) _)

include odd hi covers detect ram in
theorem profile_tail (small : A.multiplier I ≤ 1) (r : ℕ) :
    mass (A.law I) (fun x => r ≤ A.profileRank D I x) ≤
      mass A.primeWeight (A.screen B F T) + (13/2) * (∑ q, A.primeWeight q) / 2^r := by
  apply (A.profile_product D I B F T ram odd hi S covers detect r).trans
  exact add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [small]) A.total_pos.le) (by positivity)) _

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.profile_moment
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.profile_product
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.profile_tail
