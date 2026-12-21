import Bridge.PowerReplacementMoment

/-!
# Replacing a burn-in condition by a product

If the effective probability at position i is ρᵢ, averaging (1/3)^m
over the number m of effective positions yields ∏ᵢ (1−2ρᵢ/3).
The bound uses the actual initial rank of the baseline profile.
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

def rho (i : Fin m) : ℚ := (p.val : ℚ)^((A.panel i).n+1) / (p.val : ℚ)^(d+1)

theorem probability_eq (s : Finset (Fin m)) :
    A.probability s = (∏ i ∈ s, A.rho i) * ∏ i ∈ sᶜ, (1-A.rho i) := by
  unfold probability
  rw [← Finset.prod_mul_prod_compl s]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [flag,hi,Sampling.chance,rho]
  · exact Finset.prod_congr rfl fun i hi => by
      simp [flag,Finset.mem_compl.mp hi,Sampling.chance,rho]

theorem probability_nonneg (s : Finset (Fin m)) : 0 ≤ A.probability s := by
  unfold probability
  refine Finset.prod_nonneg fun i _ => ?_
  rw [Sampling.chance_eq p _ _ (Nat.succ_le_succ (A.panel i).le)]
  positivity

theorem generating (t : Fin m → ℚ) :
    (∑ s, (∏ i ∈ s, t i) * A.probability s) =
      ∏ i, (1 + (t i - 1) * A.rho i) := by
  have e (i : Fin m) : 1 + (t i - 1) * A.rho i = t i * A.rho i + (1 - A.rho i) := by ring
  simp only [e]
  rw [Fintype.prod_add (fun i => t i * A.rho i) (fun i => 1-A.rho i)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [A.probability_eq,Finset.prod_mul_distrib,mul_assoc]

def reduction : ℚ := ∏ i, (1 - 2 * A.rho i / 3)

theorem average :
    (∑ s, (1/3)^s.card * A.probability s) = A.reduction := by
  have e := A.generating (fun _ => 1/3)
  simp only [Finset.prod_const] at e
  rw [e]
  exact Finset.prod_congr rfl fun i _ => by ring

theorem reduction_nonneg : 0 ≤ A.reduction := by
  rw [← A.average]
  exact Finset.sum_nonneg fun s _ => mul_nonneg (by positivity) (A.probability_nonneg s)

theorem combine (h mass₀ : ℚ) :
    (∑ s, ((1/3)^s.card * h + 11/2) * (mass₀ * A.probability s)) =
    (A.reduction * h + 11/2) * mass₀ := by
  have e (s : Finset (Fin m)) :
      ((1/3)^s.card * h + 11/2) * (mass₀ * A.probability s) =
        ((1/3)^s.card * A.probability s) * (h * mass₀) + A.probability s * (11/2 * mass₀) :=
    by ring
  simp only [e,Finset.sum_add_distrib,← Finset.sum_mul,A.average,A.probability_total]
  ring

variable {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)
  (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S)
  (detect : ∀ i, Split.Detects E p (A.panel i).n S (A.panel i).band F T)

include odd hi covers detect in
theorem array_moment :
    moment A.joint (A.rawRank D) (fun x => A.rare F T (A.core x).1) ≤
      (A.reduction * 2^A.base.rank + 11/2) * (∑ q, A.primeWeight q) := by
  rw [A.sum_moment,← A.combine]
  exact Finset.sum_le_sum fun s _ => A.moment_on D s F T odd hi S covers (fun i _ => detect i)

include odd hi covers detect in
theorem array_product (r : ℕ) :
    mass A.joint (fun x => r ≤ A.rawRank D x) ≤
      mass A.primeWeight (A.rare F T) +
      (A.reduction * 2^A.base.rank + 11/2) * (∑ q, A.primeWeight q) / 2^r := by
  rw [← A.common_mass F T]
  exact (moment_tail _ _ _ A.joint_nonneg r).trans (add_le_add_right
    (div_le_div_of_nonneg_right (A.array_moment D F T odd hi S covers detect) (by positivity)) _)

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.generating
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.array_moment
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.array_product
