import Bridge.PowerReplacementStopped

/-!
# Transporting the stopped moment through the mask equivalence

Only the prime product in the exceptional event is enlarged, exactly
as for the cut-based tail. The first moment is then recombined over
the possible effective sets with their true probabilities.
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

variable (s : Finset (Fin m))

theorem conditioned_moment (h : Row (A.pick s).X → ℕ) (R : Row (A.pick s).X → Prop) :
    moment (A.conditioned s) (h ∘ A.chosen s) (R ∘ A.chosen s) =
    moment ((A.pick s).measure D) h R * ∑ y, A.adjustment s y := by
  have split :
      moment (A.conditioned s) (h ∘ A.chosen s) (R ∘ A.chosen s) =
      ∑ z : Row (A.pick s).X × A.Rejected s,
        OneClass.potential ((A.pick s).measure D) h (fun y => ¬R y) z.1 * A.adjustment s z.2 := by
    apply Fintype.sum_equiv (A.disintegrate s)
    intro x
    change OneClass.potential _ _ _ x =
      OneClass.potential _ _ _ (A.chosen s x) * A.adjustment s (A.reject s x)
    by_cases hr : R (A.chosen s x) <;>
      simp [OneClass.potential,hr,conditioned,A.joint_on D s,mul_right_comm]
  rw [split,Fintype.sum_prod_type,moment,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]

theorem conditioned_chance :
    (∑ x, A.conditioned s x) = (∑ q, A.primeWeight q) * A.probability s := by
  have h := A.mask_mass s A.coreWeight
  rw [A.total_core] at h
  rw [← h]
  change _ = mass A.joint (fun x => A.mask x = s)
  rw [A.joint_partition,Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · have hs (x : A.On s) : A.mask x.val = s := x.property
    simp [mass,hs]
  · intro t _ ne
    have hn (x : A.On t) : A.mask x.val ≠ s := fun e => ne (x.property.symm.trans e)
    simp [mass,hn]

theorem sum_moment (h : A.Raw → ℕ) (R : A.Raw → Prop) :
    moment A.joint h R =
      ∑ t, moment (A.conditioned t) (fun x => h x.val) (fun x => R x.val) := by
  unfold moment
  rw [← (Equiv.sigmaFiberEquiv A.mask).sum_comp,Fintype.sum_sigma]
  rfl

variable {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)
  (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S)
  (detect : ∀ i ∈ s, Split.Detects E p (A.panel i).n S (A.panel i).band F T)

include odd hi covers detect in
theorem moment_on :
    moment (A.conditioned s) (fun x => A.rawRank D x.val)
      (fun x => A.rare F T (A.core x.val).1) ≤
    ((1/3)^s.card * 2^A.base.rank + 11/2) * ((∑ q, A.primeWeight q) * A.probability s) := by
  let H := (A.pick s).rank D
  let R := F.exceptional ((A.pick s).strip D).prior T
  have hr : (fun x : A.On s => A.rawRank D x.val) = H ∘ A.chosen s :=
    funext (A.rank_on D s)
  have h := (A.pick s).stopped D F T odd hi S covers (fun i => detect _ (positions s i).property)
  have b := mul_le_mul_of_nonneg_right h
    (Finset.sum_nonneg (s := Finset.univ) fun y _ => A.adjustment_nonneg s y)
  rw [mul_assoc,← A.conditioned_total s,A.conditioned_chance s] at b
  rw [hr]
  have hc : ∀ x : A.On s, (R ∘ A.chosen s) x → A.rare F T (A.core x.val).1 :=
    A.rare_of_picked s F T
  apply (moment_anti _ _ (A.conditioned_nonneg s) hc).trans
  rw [A.conditioned_moment D s H R]
  exact b

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.conditioned_chance
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.moment_on
