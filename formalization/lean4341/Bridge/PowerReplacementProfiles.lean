import Bridge.PowerReplacementPrices

/-!
# Full profiles with a common conductor charge

Draw all selected marks and a label vector on I, retaining the other
base labels. A common integer B divisible by the ramified base primes
gives the same support screen for every choice of the exterior labels.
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

abbrev Survey := A.Raw × Inputs p d I

def changeBase (z : Inputs p d I) : ArrayData E p d m :=
  {A with base := A.base.vary I z}

def assemble (x : A.Survey I) : Assignment E p d :=
  (A.changeBase I x.2).assigned D x.1

def profileRank (x : A.Survey I) := (A.assemble D I x).rank

theorem profile_rank (x : A.Survey I) :
    A.profileRank D I x = (A.changeBase I x.2).rawRank D x.1 := rfl

def law := Resample.product (Inputs p d I) A.joint

theorem law_total : (∑ x, A.law I x) = ∑ q, A.primeWeight q :=
  (Resample.product_total A.joint).trans A.total_joint

theorem law_nonneg (x : A.Survey I) : 0 ≤ A.law I x :=
  Resample.product_nonneg A.joint A.joint_nonneg x

def read (x : A.Survey I) := (A.core x.1).1

theorem law_prime (P : A.PrimeRow → Prop) :
    mass (A.law I) (fun x => P (A.read I x)) = mass A.primeWeight P :=
  (Resample.first A.joint (fun x => P (A.core x).1)).trans
    ((A.joint_first (fun y => P y.1)).trans (A.first P))

theorem law_moment (P : A.PrimeRow → Prop) :
    moment (A.law I) (A.profileRank D I) (fun x => P (A.read I x)) =
      (∑ z : Inputs p d I, moment A.joint ((A.changeBase I z).rawRank D)
        (fun x => P (A.core x).1)) / Fintype.card (Inputs p d I) := by
  unfold moment
  rw [Fintype.sum_prod_type,Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : P (A.core x).1 <;>
    simp [OneClass.potential,read,h,law,Resample.product,profile_rank,div_mul_eq_mul_div]

variable (B : ℕ)
  {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)

def completed (q : A.PrimeRow) : ℕ := B * ∏ i, (q i).val.val

def screen := F.exceptional (fun _ : Unit => A.completed B) T

theorem screen_of_rare (ram : ∀ v, ramified v A.base.seed → v.val ∣ B)
    (z : Inputs p d I) (q : A.PrimeRow) (h : (A.changeBase I z).rare F T q) :
    A.screen B F T q := by
  obtain ⟨i,u,hu,large,dvd⟩ := h
  have le : (A.changeBase I z).conductorProduct q ∣ A.completed B q :=
    Nat.mul_dvd_mul_right ((A.base.vary I z).product_dvd ∅ ram) _
  exact ⟨i,u,hu,large,dvd.trans le⟩

variable (ram : ∀ v, ramified v A.base.seed → v.val ∣ B)
  (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S)
  (detect : ∀ i, Split.Detects E p (A.panel i).n S (A.panel i).band F T)

include odd hi covers detect ram in
theorem moment_fixed (z : Inputs p d I) :
    moment A.joint ((A.changeBase I z).rawRank D) (fun x => A.screen B F T (A.core x).1) ≤
      (A.reduction * 2^(A.base.vary I z).rank + 11/2) * (∑ q, A.primeWeight q) := by
  have le : ∀ x : A.Raw, (A.changeBase I z).rare F T (A.core x).1 → A.screen B F T (A.core x).1 :=
    fun x => A.screen_of_rare I B F T ram z (A.core x).1
  exact (moment_anti _ _ A.joint_nonneg le).trans
    ((A.changeBase I z).array_moment D F T odd hi S covers detect)

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.law_prime
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.law_moment
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.moment_fixed
