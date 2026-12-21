import Bridge.PowerReplacementTame
import Bridge.PowerReplacementStratum

/-!
# Exact label support at the full cyclotomic level

The analytic cyclic label weight on a good band is the lower split
indicator times the number of full generators. This uses the order in
G even when only a proper quotient acts on the tuple.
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
open Assignment (Inputs)
open ECPoints.Conductor ECPoints.Conductor.HaarFinite

namespace InertiaType
variable {G : Type} [CommGroup G] {ℓ : G →* Sampling.Cyclic p (d+1)}
  {C : Subgroup G} {h n : ℕ} (H : InertiaType ℓ C h n)

include H in
theorem projected_degree : (Nat.card (C.map ℓ)).factorization p.val = n+1 := by
  rw [H.image,Nat.factorization_pow_self p.property]

variable [Fintype G]

include H in
theorem cyclic_mem : C ∈ cyclicSubgroups G :=
  (mem_cyclicSubgroups G).mpr ⟨H.C_ne,H.cyclic⟩

abbrev marks (U : PrimeSet) (q : Nat.Primes) (C : Subgroup G) :=
  (Tame.labels G U q).filter fun g => Subgroup.zpowers g = C

include H in
theorem mark_iff {U : PrimeSet} {q : Nat.Primes} (free : q ∉ U)
    (dv : Nat.card C ∣ q.val-1) (g : G) :
    g ∈ marks U q C ↔ Subgroup.zpowers g = C := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  rw [Tame.labels,ite_eq_right free,tameInertiaElems,Finset.mem_filter]
  refine ⟨Finset.mem_univ g,?_,?_⟩
  · intro e
    exact H.C_ne (by rw [← h,e]; simp)
  · rwa [← h,Nat.card_zpowers] at dv

def generatorEquiv {U : PrimeSet} {q : Nat.Primes} (H : InertiaType ℓ C h n)
    (free : q ∉ U) (dv : Nat.card C ∣ q.val-1) :
    ↥(marks U q C) ≃ Generator C :=
  Equiv.subtypeEquivRight (H.mark_iff free dv)

end InertiaType

namespace ArrayData.MarkLift
variable {G : Type} [CommGroup G] {A : ArrayData E p d m} {ℓ : G →* Sampling.Cyclic p (d+1)}
  (R : A.MarkLift ℓ)
variable (U : PrimeSet)

/-- Exclusions only constrain primes which can actually be selected. -/
def Avoids (_ : A.MarkLift ℓ) (U : PrimeSet) : Prop := ∀ i, ∀ q ∈ (A.panel i).band.eligible (A.panel i).K, q ∉ U

variable (away : R.Avoids U)

include away in
theorem cyclic_weight (i : Fin m) {q : Nat.Primes} (hq : q ∈ (R.levels.band i).primes) :
    CyclicLabels.weight U (R.sub i) (fun v => width E p v = 2) q =
      if Split.All (Split.lower E p (R.levels.h i)) q
      then (Nat.totient (p.val^(R.levels.h i+1)) : ℝ) else 0 := by
  have he : Split.All (Split.lower E p (R.levels.h i)) q ↔
      width E p q = 2 ∧ q ∉ U ∧ Nat.card (R.sub i) ∣ q.val-1 := by
    have had : q ∈ (A.panel i).band.eligible (A.panel i).K ↔
        Split.All (Split.lower E p (R.levels.h i)) q := by
      rw [R.eligible_eq,Split.Band.eligible,Finset.mem_filter,and_iff_right hq]
    rw [← had]
    exact ⟨fun h => ⟨((R.eligible_iff i q).mp h).2.1,away i q h,
      ((R.eligible_iff i q).mp h).2.2⟩,fun h => (R.eligible_iff i q).mpr ⟨hq,h.1,h.2.2⟩⟩
  unfold CyclicLabels.weight
  rw [he,(R.info i).order]
  split_ifs <;> rfl

variable [Fintype G]

include away in
theorem marks_card_at (i : Fin m) (q : A.PrimeRow) :
    (InertiaType.marks U (q i).val (R.sub i)).card = Nat.totient (p.val^(R.levels.h i+1)) := by
  rw [CyclicLabels.card U _ (R.info i).cyclic_mem,
    ite_eq_left ⟨away i _ (q i).property,((R.eligible_iff i _).mp (q i).property).2.2⟩,
    (R.info i).order]

def labelsEquiv (away : R.Avoids U) (q : A.PrimeRow) :
    (∀ i, ↥(InertiaType.marks U (q i).val (R.sub i))) ≃ R.Marks :=
  Equiv.piCongrRight fun i => (R.info i).generatorEquiv (away i _ (q i).property)
    ((R.eligible_iff i _).mp (q i).property).2.2

end ArrayData.MarkLift
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.InertiaType.mark_iff
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.cyclic_weight
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.marks_card_at
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.MarkLift.labelsEquiv
