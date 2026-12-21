import Bridge.PowerReplacementPanel
import Bridge.PowerResampleJoint

/-!
# Marked cyclic width-two tail and the prime marginal

The entire exceptional support test has exactly its mass under the
prime product law. No loss proportional to the number of labels or
to the size of the orientation set is required. The counting version
compares proportions of marked rows and unmarked prime rows.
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

abbrev PrimeRow := ∀ i, ↥((A.panel i).band.eligible (A.panel i).K)
abbrev MarkRow := ∀ i, (A.panel i).Y

def unpack : Row A.X ≃ A.PrimeRow × A.MarkRow where
  toFun x := (fun i => (x i).1,fun i => (x i).2)
  invFun yz i := (yz.1 i,yz.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem markings : Fintype.card A.MarkRow =
    ∏ i, p.val^(A.panel i).n * (p.val-1) * p.val^((A.panel i).n+1) := by
  unfold MarkRow
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => Choice.card p d _ (A.panel i).le

theorem available : Nonempty A.MarkRow := by
  apply Fintype.card_pos_iff.mp
  unfold MarkRow
  rw [Fintype.card_pi]
  exact Finset.prod_pos fun i _ => Choice.positive p d _ (A.panel i).le

def primeWeight (q : A.PrimeRow) := ∏ i, (A.panel i).band.ω (q i).val

def prior (i : Fin m) (q : A.PrimeRow) :=
  A.base.product ∅ * ∏ j ∈ earlier m i.val, (q j).val.val

theorem row_weight (y : Row A.X) :
    weight (A.strip D).w y = Resample.product A.MarkRow A.primeWeight (A.unpack y) := by
  change (∏ i, (A.panel i).band.ω (y i).1.val / (Fintype.card (A.panel i).Y : ℚ)) =
    (∏ i, (A.panel i).band.ω (y i).1.val) / (Fintype.card A.MarkRow : ℚ)
  unfold MarkRow
  rw [Finset.prod_div_distrib,Fintype.card_pi,Nat.cast_prod]

theorem marginal (P : A.PrimeRow → Prop) :
    mass (weight (A.strip D).w) (fun y => P (A.unpack y).1) = mass A.primeWeight P := by
  let _ := A.available
  rw [← Resample.first (L := A.MarkRow) A.primeWeight P]
  unfold mass
  apply Fintype.sum_equiv A.unpack
  intro y
  rw [A.row_weight]
  rfl

theorem exceptional {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ) :
    mass (weight (A.strip D).w) (F.exceptional (A.strip D).prior T) =
      mass A.primeWeight (F.exceptional A.prior T) :=
  A.marginal D (F.exceptional A.prior T)

theorem total :
    (∑ y, weight (A.strip D).w y) = ∏ i, (A.panel i).band.mass (A.panel i).K := by
  unfold Positions.weight
  rw [← Fintype.prod_sum (A.strip D).w]
  exact Finset.prod_congr rfl fun i _ => (A.panel i).reads.total

section Weighted

def conductorProduct (q : A.PrimeRow) :=
  A.base.product ∅ * ∏ j, (q j).val.val

theorem prior_dvd (i : Fin m) (q : A.PrimeRow) : A.prior i q ∣ A.conductorProduct q :=
  Nat.mul_dvd_mul_left (A.base.product ∅) (Finset.prod_dvd_prod_of_subset (earlier m i.val)
    Finset.univ (fun j => (q j).val.val) (Finset.subset_univ _))

def rank (x : Row A.X) :=
  finrank (ZMod p) (((A.strip D).batch x).assignment.space ∅)

def measure (x : Row A.X) := weight (A.strip D).w x

theorem total_prime :
    (∑ x, A.primeWeight x) = ∏ i, (A.panel i).band.mass (A.panel i).K := by
  have eq := A.marginal Orientation.north (fun _ => True)
  simp only [mass,ite_true] at eq
  exact eq.symm.trans (A.total Orientation.north)

variable {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)
  (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S)
  (detect : ∀ i, Split.Detects E p (A.panel i).n S (A.panel i).band F T)

include odd hi covers detect in
theorem tail {u δ : ℚ} (window : Window u δ (c₃ E p) (m + A.base.hits.card) m)
    (small : 1580*δ ≤ 337*u) (r : ℕ) :
    mass (A.measure D) (fun x => r ≤ A.rank D x) ≤
      mass A.primeWeight (F.exceptional A.prior T) +
      (13/2) * (∑ q, A.primeWeight q) / 2^r := by
  have bound := (A.strip D).tail F T odd hi S covers (fun i => (A.panel i).n)
    (fun i => (A.panel i).band) (A.reads D) detect window small r
  rw [A.exceptional D F T,A.total D,← A.total_prime] at bound
  exact bound

end Weighted

section Rates
variable {Ω : Type} [Fintype Ω]

def rate (P : Ω → Prop) : ℚ := (Fintype.card {x // P x} : ℚ) / Fintype.card Ω

theorem scale (μ : Ω → ℚ) (P : Ω → Prop) (a : ℚ) (eq : ∀ x, μ x = a) :
    mass μ P = (∑ x, μ x) * rate P := by
  have he : μ = fun _ => a := funext eq
  subst μ
  cases isEmpty_or_nonempty Ω with
  | inl _ => simp [mass]
  | inr _ =>
    have h : (Fintype.card Ω : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    unfold mass rate
    rw [← Finset.sum_filter,Finset.sum_const,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,nsmul_eq_mul,Fintype.card_subtype]
    field_simp

end Rates

def Counting : Prop := ∀ i, ∀ q ∈ (A.panel i).band.primes, (A.panel i).band.ω q = 1

variable (unif : A.Counting)

include unif in
theorem one (q : A.PrimeRow) : A.primeWeight q = 1 :=
  Finset.prod_eq_one fun i _ => unif i _ (Finset.mem_filter.mp (q i).property).1

include unif in
theorem unit (x : Row A.X) : A.measure D x = 1 / (Fintype.card A.MarkRow : ℚ) := by
  rw [measure,A.row_weight,Resample.product,A.one unif]

theorem total_marked : (∑ x, A.measure D x) = ∑ q, A.primeWeight q :=
  (A.total D).trans A.total_prime.symm

theorem total_pos : 0 < ∑ q, A.primeWeight q := by
  rw [A.total_prime]
  exact Finset.prod_pos fun i _ => (A.panel i).positive

variable {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)
  (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S)
  (detect : ∀ i, Split.Detects E p (A.panel i).n S (A.panel i).band F T)

include unif odd hi covers detect in
theorem fraction {u δ : ℚ} (window : Window u δ (c₃ E p) (m + A.base.hits.card) m)
    (small : 1580*δ ≤ 337*u) (r : ℕ) :
    rate (fun x => r ≤ A.rank D x) ≤ rate (F.exceptional A.prior T) + (13/2) / 2^r := by
  have h := A.tail D F T odd hi S covers detect window small r
  rw [scale (A.measure D) _ _ (A.unit D unif),scale A.primeWeight _ _ (A.one unif),
    A.total_marked] at h
  apply le_of_mul_le_mul_left _ A.total_pos
  rw [mul_add,← mul_div_assoc,mul_comm _ (13/2 : ℚ)]
  exact h

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.exceptional
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.total
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.prior_dvd
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.tail
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.scale
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.fraction
