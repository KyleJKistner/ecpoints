import Bridge.PowerResampleArray
import Bridge.PowerReplacementFullLevel

/-!
# Replacing labels in different full-order strata

Each stratum has its own list of intervals, initial assignment and
set of old primes. A common screen controls exceptional fields. The
split tests run at the full inertia order, even when the cyclic
projection has smaller order. Only safe divisors of completions enter
the estimate.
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


open ECPoints.Resample

structure RankStratum (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (d : ℕ) where
  m : ℕ
  A : ArrayData E p d m
  full : A.Levels
  I : Finset Nat.Primes
  subset : I ⊆ A.base.kept
  D : Orientation
  B : ℕ
  ram : ∀ v, ramified v A.base.seed → v.val ∣ B

namespace RankStratum

variable {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)
  (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S)

variable (b : RankStratum E p d)

def model := b.A.rankModel b.D b.I b.B F T

def tests : Prop :=
  b.full.Supported F T S b.B

theorem tests_of_detects
    (ht : ∀ i, Split.Detects E p (b.full.h i) S (b.full.band i) F T) : b.tests F T S :=
  b.full.of_detects F T S b.B ht

def weight : ℚ := ∑ q, b.A.primeWeight q

def fits : Prop := b.A.base.load b.I ≤ b.A.credit

theorem positive : 0 < b.weight := b.A.total_pos

include odd hi covers in
theorem estimate (ht : b.tests F T S) :
    (b.model F T).moment 2 ≤ (b.A.multiplier b.I + 11/2) * b.weight := by
  unfold model
  rw [b.A.rankModel_moment b.D b.I b.B F T b.subset]
  exact b.full.profile_moment_on b.D F T odd hi S covers b.I b.B b.ram ht

include odd hi covers in
theorem credit (ht : b.tests F T S) (hf : b.fits) :
    (b.model F T).moment 2 ≤ (13/2) * b.weight :=
  (b.estimate F T odd hi S covers ht).trans
    (mul_le_mul_of_nonneg_right (by linarith only [b.A.sufficient b.I hf]) b.positive.le)

variable {ι : Type} [Fintype ι] (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i)
  (s : ι → RankStratum E p d)

def joint := RankModel.mixture w hw (fun i => (s i).model F T)

include odd hi covers in
theorem budget (ht : ∀ i, (s i).tests F T S) (hf : ∀ i, (s i).fits)
    {C : ℚ} (normalize : ∑ i, w i * (s i).weight ≤ C) :
    (joint F T w hw s).moment 2 ≤ (13/2) * C := by
  apply (RankModel.mixture_bound w hw _ (fun i =>
    (s i).credit F T odd hi S covers (ht i) (hf i))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left normalize (by norm_num : (0:ℚ) ≤ 13/2))
  rw [Finset.mul_sum]
  exact (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _).le

end RankStratum
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.RankStratum.estimate
#print axioms ECPoints.PowerLocal.Replacement.RankStratum.budget
