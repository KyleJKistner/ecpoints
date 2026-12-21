import Bridge.ProcyclicTiltSubset
import Bridge.HaarFiniteBothCounts

/-!
# Link an arbitrary ordered selection to the actual inertia counts
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ)
    (π : G →* Sampling.Cyclic p (d+1))

local notation "M" => Sampling.Cyclic p (d+1)

open ECPoints.Conductor ECPoints.Statement ECPoints.Global.NorthBridge
open ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North Module
attribute [local instance] isGalois_fixedField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet) (T : Set Nat.Primes)
   (hp : 3 ≤ p.val) (hG : IsPGroup p.val G) (φ : MarkedExt G)

open Harmonic
variable (X : ℝ) (l : List Nat.Primes)

local notation "A₀" => Margin.active π
local notation "I₀" => exterior p d π E S T φ hp
local notation "J₀" => l.map (inertiaType φ)

/-- Repetitions of inertia types are allowed. Distinct slots use distinct
primes. A masked site is not also charged in the exterior. -/
structure Slots (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet) (T : Set Nat.Primes)
    (φ : MarkedExt G) (X : ℝ) (l : List Nat.Primes) : Prop where
  distinct : l.Nodup
  active : ∀ q ∈ l, inertiaType φ q ∈ Margin.active π
  outside : ∀ q ∈ l, q ∉ ({p} ∪ S : PrimeSet)
  test : ∀ q ∈ l, Intervals.selected X q ∧ MarkedData.width E p q = 1
  masked : ∀ q ∈ l, q ∈ T

variable (slots : Slots p d π E S T φ X l)

theorem exterior_out {q : Nat.Primes} (hq : q ∈ (I₀)) : q ∉ ({p} ∪ S : PrimeSet) := by
  obtain ⟨ha,_,hs⟩ := (mem_exterior p d π E S T hp φ).mp hq
  rintro h
  rcases mem_union.mp h with h|h
  · exact ha.1 (.inl (mem_singleton.mp h))
  · exact hs h

theorem exterior_le (j : ℕ) {D : Subgroup G} (hd : D ∈ (A₀)) :
    tally (fun q : ↥(I₀) => inertiaType φ q.val)
      (fun q => MarkedData.width E p q.val) D j ≤ fullNumber E p S D j φ := by
  rw [tally_card]
  refine sites_le ({p} ∪ S : PrimeSet) φ D ((mem_cyclicSubgroups G).mp
    ((Margin.mem_active π).mp hd).1).1 _ _ ?_
  intro q hq
  obtain ⟨h,t⟩ := mem_filter.mp hq
  exact ⟨exterior_out p d π E S T hp φ h,t⟩

include slots
theorem slot_active : ∀ D ∈ (J₀), D ∈ (A₀) := by
  intro D hD
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hD
  exact slots.active q hq

theorem slot_le {D : Subgroup G} (hd : D ∈ (A₀)) :
    ((J₀).count D : ℝ) ≤ chosenNumber E p S D 1 X φ := by
  rw [slots_count φ l slots.distinct]
  refine sites_le ({p} ∪ S : PrimeSet) φ D ((mem_cyclicSubgroups G).mp
    ((Margin.mem_active π).mp hd).1).1 _ _ ?_
  intro q hq
  obtain ⟨h,t⟩ := mem_filter.mp hq
  exact ⟨slots.outside q (List.mem_toFinset.mp h),slots.test q (List.mem_toFinset.mp h),t⟩



theorem exterior_slot_le {D : Subgroup G} (hd : D ∈ (A₀)) :
    tally (fun q : ↥(I₀) => inertiaType φ q.val)
      (fun q => MarkedData.width E p q.val) D 1 + (J₀).count D ≤
      fullNumber E p S D 1 φ := by
  let A := (I₀).filter fun q => MarkedData.width E p q = 1 ∧ inertiaType φ q = D
  let B := l.toFinset.filter fun q => inertiaType φ q = D
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro q hq hq'
    exact ((mem_exterior p d π E S T hp φ).mp (mem_filter.mp hq).1).2.1
      (slots.masked q (List.mem_toFinset.mp (mem_filter.mp hq').1))
  rw [tally_card,slots_count φ l slots.distinct,← Nat.cast_add,← card_union_of_disjoint dis]
  refine sites_le ({p} ∪ S : PrimeSet) φ D ((mem_cyclicSubgroups G).mp
    ((Margin.mem_active π).mp hd).1).1 _ _ ?_
  intro q hq
  rcases mem_union.mp hq with hq|hq
  · obtain ⟨h,t⟩ := mem_filter.mp hq
    exact ⟨exterior_out p d π E S T hp φ h,t⟩
  · obtain ⟨h,t⟩ := mem_filter.mp hq
    have h' := List.mem_toFinset.mp h
    exact ⟨slots.outside q h',(slots.test q h').2,t⟩

theorem slot_loss :
    ∑ D ∈ (A₀), (chosenNumber E p S D 1 X φ - ((J₀).count D : ℝ)) =
      (∑ D ∈ (A₀), chosenNumber E p S D 1 X φ) - l.length := by
  have sub : (J₀).toFinset ⊆ (A₀) :=
    fun _ h => slot_active p d π E S T φ X l slots _ (List.mem_toFinset.mp h)
  have h : ∀ D ∈ (A₀), D ∉ (J₀).toFinset → (J₀).count D = 0 :=
    fun _ _ hd => List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hd)
  rw [sum_sub_distrib,← Nat.cast_sum,← sum_subset sub h,List.sum_toFinset_count_eq_length,
    List.length_map]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.exterior_out
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.exterior_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.slot_active
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.slot_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.exterior_slot_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.slot_loss
