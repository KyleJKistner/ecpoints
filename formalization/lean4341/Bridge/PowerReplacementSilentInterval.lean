import Bridge.PowerReplacementSilentFirst
import Bridge.PowerLocalPivot

/-!
# Rational interval bands after the fixed exclusions

The assigned expected count remains a parameter. Admissibility and
positivity come from the actual inertia generator at the occupied
prime. They do not use the expected count.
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
open ECPoints.Statement
attribute [local instance] isGalois_fixedField
variable {G : Type} [CommGroup G] {ℓ : G →* Sampling.Cyclic p (d+1)}

namespace ConductorBands
variable {J : ConductorBands E m ℓ}
namespace SilentBand

def region (p : Nat.Primes) (T : PrimeSet) (X : ℝ) (i : ℕ) : PrimeSet :=
  ((Finset.range (⌊Intervals.b X i⌋₊ + 1)).subtype Nat.Prime : PrimeSet).filter
    fun q => Box.interval X i q ∧ q ∉ ({p} ∪ T : PrimeSet)

variable (p) (T : PrimeSet) (X : ℝ) (i : ℕ)

theorem mem_region (q : Nat.Primes) :
    q ∈ region p T X i ↔ Box.interval X i q ∧ q ∉ ({p} ∪ T : PrimeSet) := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  exact Finset.mem_subtype.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h.1.2)))

theorem region_disjoint (hx : 1 < X) {i j : ℕ}
    (hi : i ∈ Intervals.indices X) (hj : j ∈ Intervals.indices X) (ne : i ≠ j) :
    Disjoint (region p T X i) (region p T X j) :=
  Finset.disjoint_left.mpr fun q hq hr => ne
    (Box.interval_unique hx hi hj ((mem_region _ _ _ _ q).mp hq).1
      ((mem_region _ _ _ _ q).mp hr).1)

def rawBand (e : ℚ) : Split.Band :=
  ⟨region p T X i,fun _ => 1,e⟩

variable {p X}

omit [E.IsElliptic] in
theorem region_good (hb : ∀ r, bad E p r → r ∈ ({p} ∪ T : PrimeSet))
    {i : ℕ} {q : Nat.Primes} (hq : q ∈ region p T X i) :
    ¬ bad E p q := fun h => ((mem_region p T X i q).mp hq).2 (hb q h)

theorem raw_positive (hb : ∀ r, bad E p r → r ∈ ({p} ∪ T : PrimeSet))
    {i : ℕ} {q : Nat.Primes} (hq : q ∈ region p T X i) (hw : width E p q = 2)
    {n : ℕ} (hd : p.val^(n+1) ∣ q.val-1) (e : ℚ) :
    0 < (rawBand p T X i e).mass (Split.lower E p n) := by
  have good := region_good T hb hq
  have hh : Split.All (Split.lower E p n) q :=
    (Split.lower_iff E p n q (fun h => good (.inl h))
      (by_contra fun h => good (.inr h))).mpr ⟨hw,hd⟩
  refine Finset.sum_pos' (fun r _ => ?_) ⟨q,hq,?_⟩
  · split <;> exact (by norm_num [rawBand])
  · rw [ite_eq_left hh]
    exact zero_lt_one

variable [Fintype G] (hG : IsPGroup p.val G)

def height (p : Nat.Primes) (C : Subgroup G) := (Nat.card C).factorization p.val - 1

include hG in
theorem of_projected (g : G) (live : ℓ g ≠ 1) :
    InertiaType ℓ (Subgroup.zpowers g) (height p (Subgroup.zpowers g))
      (Pivot.degree p d ℓ (Subgroup.zpowers g) - 1) := by
  let C := Subgroup.zpowers g
  have hg : g ≠ 1 := fun h => live (by rw [h,map_one])
  have hc : C ≠ ⊥ := fun h => hg (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_zpowers g))
  have hm : C.map ℓ ≠ ⊥ :=
    fun h => live (Subgroup.mem_bot.mp (h ▸ show ℓ g ∈ C.map ℓ from ⟨g,Subgroup.mem_zpowers g,rfl⟩))
  have he := (Pivot.degree_pos_iff p d ℓ C).mpr hm
  have hz : C ∈ cyclicSubgroups G := (mem_cyclicSubgroups G).mpr ⟨hc,inferInstance⟩
  refine ⟨inferInstance,?_,?_⟩
  · obtain ⟨j,e⟩ := Pivot.cyclic_card p C hG hz
    change Nat.card C = p.val^(height p C+1)
    rw [height,e,Nat.factorization_pow_self p.property,Nat.add_sub_cancel]
  · change Nat.card (C.map ℓ) = p.val^(Pivot.degree p d ℓ C-1+1)
    rw [Nat.sub_add_cancel he,Pivot.card_map]

theorem of_full {C : Subgroup G} {n : ℕ} (hc : C ∈ cyclicSubgroups G)
    (order : Nat.card C = p.val^(n+1)) (full : C.map ℓ = ⊤) :
    InertiaType ℓ C n d :=
  ⟨((mem_cyclicSubgroups G).mp hc).2,order,
    (Pivot.card_map p d ℓ C).trans
      (congrArg (p.val ^ ·) ((Pivot.degree_full_iff p d ℓ C).mpr full))⟩

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.raw_positive
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.of_projected
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.of_full
