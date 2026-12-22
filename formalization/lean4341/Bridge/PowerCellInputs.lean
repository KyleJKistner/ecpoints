import Bridge.PowerCellActual
import Bridge.CommonHistoryAllSlots

/-!
# Deterministic hypotheses for an observed silent slot
The conductor in the exception test belongs to the original marked character.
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

variable (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (a b : ↥(MarkedSpace G X))
local notation "m₀" => markedCoordinates p hp hG a
local notation "m₁" => markedCoordinates p hp hG b
local notation "x₀" => reduced T (m₀)
local notation "x₁" => reduced T (m₁)
local notation "B₀" => retained E p (x₀)

local notation "C₀" => code E p k ℓ (B₀) move
local notation "L₀" => label (C₀) X (x₀)


variable (ready : BoxReady X (reduced T (markedCoordinates p hp hG a)))
    (i : ↥(occupied X (reduced T (markedCoordinates p hp hG a))))
local notation "q₀" => occupant X (x₀) i
local notation "g₀" => Split.value (x₀) (q₀)
local notation "S₀" => (Union.union (Singleton.singleton p) T : PrimeSet)
local notation "Z₀" => tameReading p k ℓ (B₀) (observed p T hp hG a i)


theorem support_divides {q : Nat.Primes} (hs : q ∈ Split.support (x₀)) :
    q.val ∣ kwConductor (ECPoints.Statement.fixedField a.val) := by
  have h := reduced_conductor T (m₀)
  rw [realize_marked] at h
  refine dvd_trans (Nat.dvd_of_mem_primeFactors ((Split.mem_support (x₀) q).mp hs)) ?_
  exact h.symm ▸ dvd_mul_left _ _

theorem covered : ∀ v ∈ (B₀), v ∈ (S₀) ∨
    v.val ∣ kwConductor (ECPoints.Statement.fixedField a.val) := by
  intro v hv
  exact (Finset.mem_union.mp hv).imp_right fun h =>
    support_divides p T hp hG a (Finset.mem_filter.mp h).1

theorem nonzero_width : ∀ v ∈ (B₀), v ∈ (S₀) ∨ MarkedData.width E p v ≠ 0 := by
  intro v hv
  rcases Finset.mem_union.mp hv with h|h
  · exact .inl h
  exact .inr (Finset.mem_filter.mp h).2

include ready in
theorem bound_actual : ((B₀).card : ℝ) ≤ Real.log (Real.log X) ^ 2 + (S₀).card := by
  have h := bound E p (x₀)
  have hc : ((B₀).card : ℝ) ≤ ((S₀).card : ℝ) + (x₀).1.val.primeFactors.card := by
    exact_mod_cast h
  rw [add_comm] at hc
  exact hc.trans (add_le_add_left ready.few _)

theorem original_divides : (q₀).val ∣ kwConductor (ECPoints.Statement.fixedField a.val) :=
  support_divides p T hp hG a (occupant_spec X (x₀) i).1


open ECPoints.PowerLocal.Replacement
variable (active : move i.val) (silent : MarkedData.width E p (occupant X
      (reduced T (markedCoordinates p hp hG a)) i) = 0)

include ready active silent

theorem actual_slot :
    ((q₀),(g₀)) ∈ Marking.slot E p k ℓ (Subgroup.zpowers (g₀)) (B₀) (Z₀) (S₀)
      (Intervals.a X i.val) (Intervals.b X i.val) := by
  have h := original_mem E p k ℓ move T hp hG a i
  rw [options_eq E p k ℓ move T hp hG a ready i active silent] at h
  exact h

omit ready active silent in
theorem divides_label : orderOf (g₀) ∣ (q₀).val - 1 := by
  have h := Split.value_label (x₀) (occupant_spec X (x₀) i).1
  unfold labels at h
  split at h
  · exact (Finset.notMem_empty _ h).elim
  exact (Finset.mem_filter.mp h).2.2

theorem actual_auxiliary (ht : InertiaType ℓ (Subgroup.zpowers (g₀)) n k)
    (hk : k ≤ n) (bad : ∀ v, IsBadPrime E p v → v ∈ (S₀)) :
    Auxiliary E p k (B₀) (Z₀) (q₀) (ℓ.comp (Orientation.conductor.factor (q₀) (g₀)
      (divides_label p T hp hG a i))) :=
  Marking.aux_of_active ht hk E _ _ _ _ _ bad
    (actual_slot E p k ℓ move T hp hG a ready i active silent)
    (nonzero_width E p T hp hG a) _

end Sites
end ECPoints.Exclusion.Pair

#print axioms ECPoints.Exclusion.Pair.Sites.actual_auxiliary
