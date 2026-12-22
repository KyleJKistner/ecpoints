import Bridge.PowerCellProduct
import Bridge.CommonHistoryMarkSlots
import Bridge.PowerReplacementPrefixMass

/-!
# The physical mark set at a movable, width-zero interval

The record keeps each inertia subgroup and its projected readings.
All marks outside the movable width-zero slots are frozen exactly.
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

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (B : PrimeSet) (move : ℕ → Prop)

def code (i : ℕ) (q : Nat.Primes) (u : G) :=
  (Subgroup.zpowers u, MarkedData.width E p q, tameReading p k ℓ B (q,u),
    if move i ∧ MarkedData.width E p q = 0 then none else some (q,u))

omit [Fintype G] in
theorem remembers : preserves (code E p k ℓ B move) :=
  fun _ _ _ _ _ h => (Prod.mk.inj h).1

variable {i : ℕ} {q r : Nat.Primes} {g u : G}

omit [Fintype G] in
theorem code_at (active : move i) (silent : MarkedData.width E p r = 0) :
    code E p k ℓ B move i q g = code E p k ℓ B move i r u ↔
      Subgroup.zpowers g = Subgroup.zpowers u ∧ MarkedData.width E p q = 0 ∧
      tameReading p k ℓ B (q,g) = tameReading p k ℓ B (r,u) := by
  by_cases h : MarkedData.width E p q = 0 <;> simp [code,h,active,silent]

omit [Fintype G] in
theorem frozen (fixed : ¬(move i ∧ MarkedData.width E p r = 0))
    (h : code E p k ℓ B move i q g = code E p k ℓ B move i r u) : (q,g) = (r,u) := by
  have he := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
  rw [ite_eq_right fixed] at he
  split at he
  · contradiction
  · exact Option.some.inj he

theorem eligible (hx : 1 < X) (hi : i ∈ Intervals.indices X) (active : move i)
    (silent : MarkedData.width E p r = 0) (hu : u ≠ 1) :
    intervalPairs G S X i
      (fun q g => code E p k ℓ B move i q g = code E p k ℓ B move i r u) =
      Marking.slot E p k ℓ (Subgroup.zpowers u) B (tameReading p k ℓ B (r,u))
        S (Intervals.a X i) (Intervals.b X i) := by
  obtain ⟨_,ha,hab,_⟩ := Replacement.Split.endpoints hx hi
  ext ⟨q,g⟩
  rw [mem_intervalPairs,Marking.mem_slot,FrobeniusAverage.mem_window (zero_lt_one.trans ha).le hab]
  simp only [interval,code_at E p k ℓ B move active silent]
  by_cases hq : q ∈ S
  · simp [Tame.labels,hq]
  simp only [Tame.labels,hq,↓reduceIte,tameInertiaElems,Finset.mem_filter,Finset.mem_univ,
    true_and,not_false_eq_true,and_true]
  have ne (he : Subgroup.zpowers g = Subgroup.zpowers u) : g ≠ 1 := by
    rintro rfl
    exact hu (Subgroup.zpowers_eq_bot.mp (he.symm.trans (by simp)))
  exact ⟨fun h => ⟨h.1,h.2.2.1,h.2.1.2,h.2.2.2⟩,
    fun h => ⟨h.1,⟨ne h.2.1,h.2.2.1⟩,h.2.1,h.2.2.2⟩⟩

end Sites
end ECPoints.Exclusion.Pair
#print axioms ECPoints.Exclusion.Pair.Sites.eligible
