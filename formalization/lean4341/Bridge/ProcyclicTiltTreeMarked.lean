import Bridge.ProcyclicTiltTreeTransport
import Bridge.ProcyclicTiltTreeTest
import Bridge.ProcyclicTiltSiteLaw

/-!
# Exposure on the original marked fibre with exactly its selected width-one primes
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField


variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ}
open ECPoints.Drift ECPoints.PowerLocal.Conditioning
variable [Fintype ↥(MarkedSpace G X)] {Y : Type}
    (record : ↥(MarkedSpace G X) → Y) (good : ↥(MarkedSpace G X) → Prop)
    (φ : ↥(MarkedSpace G X))

local notation "Q₁" => Site.selected p d π E S hp hG

/-- All levels of the schedule, including its inertia types and its ordered
sites, describe actual marked fields in the indicated cell. -/
def Prepared : Prop :=
  ∃ (m : ℕ) (R : Ordered E p d m (fun x : ↥(cell record φ) => π.comp x.val.val.val)) (C : Fin m → Subgroup G),
    (∀ x : ↥(cell record φ), Set.range (R.schedule x).place = (↑((Q₁) x.val) : Set Nat.Primes)) ∧
    (∀ (x : ↥(cell record φ)) i, inertiaType x.val.val ((R.schedule x).place i) = C i) ∧
    R.Tests π C (fun x => good x.val)

include hb in
theorem original (hi : (residual E p).IsIrreducible)
    (prepared : Prepared p d π E S hp hG record good φ) :
    Site.Original p d π E S hp hG record good φ := by
  obtain ⟨m,R,C,all,fixed,tests⟩ := prepared
  let x : ↥(cell record φ) := ⟨φ,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  let Q := (Q₁) φ
  have full : Set.range (R.schedule x).place = (↑Q : Set Nat.Primes) := all x
  have pos (i : Fin m) : C i ∈ Margin.active π := by
    rw [← fixed x i]
    have h : (R.schedule x).place i ∈ Q := by
      rw [← mem_coe,← full]
      exact ⟨i,rfl⟩
    exact ((Site.mem_selected p d π E S hp hG hb φ _).mp h).2.2
  refine ⟨List.ofFn (fun i => probability p d π (C i)),?_,?_⟩
  · have perm : (List.ofFn (R.schedule x).place).Perm Q.toList := by
      rw [List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr (R.schedule x).distinct)
        (nodup_toList _)]
      intro q
      rw [List.mem_ofFn,mem_toList,← mem_coe,← full]
      rfl
    have h := (perm.map (inertiaType x.val.val)).map (probability p d π)
    rw [List.map_ofFn, List.map_ofFn] at h
    have e : (fun i => probability p d π (C i)) =
        (probability p d π) ∘ (inertiaType x.val.val ∘ (R.schedule x).place) :=
      funext fun i => congrArg (probability p d π) (fixed x i).symm
    rw [e]
    exact h
  · have last (z : ↥(cell record φ)) : R.height m z = markedRank p d π E z.val := by
      rw [Ordered.height,R.final_space]
      rfl
    have start : R.height 0 x = Site.initialRank p d π E S hp hG φ := by
      rw [Ordered.height,Ordered.space,R.mask_first,full]
      rfl
    rw [← start]
    exact transport_set last (R.exposure π C (fun y => good y.val) hp hi tests pos x)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.Prepared
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.original
