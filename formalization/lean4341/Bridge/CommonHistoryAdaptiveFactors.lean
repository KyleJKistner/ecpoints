import Bridge.CommonHistoryAdaptiveMask

/-!
# Global factors of the movable coordinates
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100

namespace ECPoints.Exclusion.Pair
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame Filter Topology
open ECPoints.PowerLocal.Box
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {I : Type}
  {S : PrimeSet} {X Y : ℝ} {p : Nat.Primes} {n : ℕ}


open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Global.NorthBridge
open FrobeniusAverage
namespace Sites

open PairSchedule PairSchedule.Adaptive
open ECPoints.Global.RelativeVariety.Residues
open scoped ECPoints.Tate
variable {m l r : ℕ}

namespace PatchingRow
open ECPoints.PowerLocal.Replacement
variable [Fintype I]

omit [Fintype G] in
def raw (z : Nat.Primes × G) : GQ →* G :=
  if h : orderOf z.2 ∣ z.1.val - 1 then Orientation.conductor.factor z.1 z.2 h else 1

omit [Fintype G] in
theorem raw_lc (z : Nat.Primes × G) : IsLocallyConstant (raw z) := by
  unfold raw
  split
  · exact Orientation.conductor.factor_lc _ _ _
  · exact IsLocallyConstant.const _

omit [Fintype G] in
theorem raw_off (z : Nat.Primes × G) (q : Nat.Primes) (hq : q ≠ z.1)
    (i : GLoc q) (hi : i ∈ inertia q) : raw z (North.loc q i) = 1 := by
  unfold raw
  split
  · exact Orientation.conductor.away _ _ _ q hq i hi
  · rfl

omit [Fintype G] in
theorem projected {k : ℕ} (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1))))
    (z : Nat.Primes × G) : ℓ.comp (raw z) = projection ℓ z := by
  unfold raw Adaptive.projection
  split
  · rfl
  · ext; exact map_one ℓ

variable (D : Box.Data G S Y I) (c : D.Config)

def inside : GQ →* G := ∏ i, raw (c i).val

theorem inside_lc : IsLocallyConstant (inside D c) :=
  Patching.product_lc _ (fun _ => raw_lc _) _

theorem valid (i : I) :
    D.pick c i ∉ S ∧ orderOf (D.mark c i) ∣ (D.pick c i).val - 1 := by
  have h := D.mark_valid c i
  unfold Tame.labels at h
  split at h
  · exact (Finset.notMem_empty _ h).elim
  · exact ⟨by assumption, (Finset.mem_filter.mp h).2.2⟩

theorem inside_off (q : Nat.Primes) (h : ∀ i, q ≠ D.pick c i)
    (g : GLoc q) (hg : g ∈ inertia q) : inside D c (North.loc q g) = 1 := by
  rw [inside,MonoidHom.finsetProd_apply]
  exact Finset.prod_eq_one fun i _ => raw_off _ _ (h i) _ hg

theorem inside_at (i : I) : Tame.read (inside D c) (D.pick c i) = D.mark c i := by
  rw [Tame.read,inside,MonoidHom.finsetProd_apply,
    Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · have h : orderOf (c i).val.2 ∣ (c i).val.1.val - 1 := (valid D c i).2
    rw [raw, dite_eq_left h]
    exact Orientation.read_factor _ _ _
  · intro j _ hj
    exact raw_off _ _ (fun e => hj (D.pick_injective c e.symm)) _ (Tame.lift_mem _)

theorem read_build (q : Nat.Primes) : Split.value (D.build c) q =
    (if q ∈ D.U then D.v q else 1) * Tame.read (inside D c) q := by
  by_cases ho : q ∈ D.U
  · have h : ∀ i, q ≠ D.pick c i :=
      fun i e => D.outside (e ▸ ho) (D.pick_region c i)
    rw [D.value_fixed c ho, ite_eq_left ho, Tame.read,inside_off D c q h _ (Tame.lift_mem q),mul_one]
  rw [ite_eq_right ho,one_mul]
  by_cases hp : ∃ i, D.pick c i = q
  · obtain ⟨i,rfl⟩ := hp
    rw [D.value_pick,inside_at]
  have h : q ∉ Split.support (D.build c) := by
    simp only [D.support_build,D.mem_sites,ho,hp,or_self,not_false_eq_true]
  rw [Split.value_off _ h,Tame.read,inside_off D c q
    (fun i e => hp ⟨i,e.symm⟩) _ (Tame.lift_mem q)]

end PatchingRow

end Sites
end ECPoints.Exclusion.Pair
