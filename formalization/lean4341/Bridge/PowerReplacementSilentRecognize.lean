import Bridge.PowerReplacementSilentLive
import Bridge.PowerReplacementSilentReadout

/-!
# Which intervals are visible after changing the marks?

The current character determines all varying width-two intervals
with their full inertia subgroups and the first width-zero interval.
The new character need not itself satisfy the original size estimates.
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

namespace Seed
variable [Fintype G] {odd : 3 ≤ p.val} {hG : IsPGroup p.val G} {T : PrimeSet}
  {C : Subgroup G} {X : ℝ} (r : Seed E p odd hG T C X)
  (ℓ : G →* Sampling.Cyclic p (d+1))
  (hb : ∀ q, bad E p q → q ∈ ({p} ∪ T : PrimeSet))
  (expected : ℕ → ℚ) {n : ℕ} (info : InertiaType ℓ C n d)

local notation "P₁" => pivot r ℓ hb expected info
local notation "J₁" => data r ℓ hb expected



theorem first_le (x : (r.pivot ℓ hb expected info).Draw r.y odd) {j : ℕ} (hj : j ∈ Intervals.indices X)
    {q : Nat.Primes} (hq : q ∈ region p T X j) (hw : width E p q = 0)
    (hg : Subgroup.zpowers (Tame.read ((P₁).assembled r.y odd x) q) = C) :
    r.silent.first.val ≤ j := by
  have hr := (mem_region p T X j q).mp hq
  by_cases hs : q ∈ (P₁).slots
  · exact (Box.interval_unique r.silent.large
      (Box.occupied_subset _ _ r.silent.first.property) hj ((r.first ℓ hb expected info q).mp hs).1 hr.1).le
  have he : Tame.read ((P₁).assembled r.y odd x) q = PowerLocal.Split.value r.t q := by
    rw [(P₁).away_zero r.y odd x hs hw, ← (P₁).away_zero r.y odd (r.draw ℓ hb expected info) hs hw,
      r.original ℓ hb expected info]
    exact (Box.reads_marked p T odd hG r.φ).value q hr.2
  rw [he] at hg
  have hu : q ∈ PowerLocal.Split.support r.t := by
    rw [← PowerLocal.Split.value_ne_one_iff]
    intro h
    exact info.C_ne (by rw [← hg,h]; simp)
  exact r.silent.first_le ((Box.mem_silentSites _ _ _ _).mpr ⟨hj,q,hu,hr.1,hw,hg⟩)

theorem must_vary (x : (r.pivot ℓ hb expected info).Draw r.y odd) {j : ℕ} (hj : j ∈ Intervals.indices X) {q : Nat.Primes}
    (hq : q ∈ region p T X j) (hw : width E p q = 2)
    (live : ℓ (Tame.read ((P₁).assembled r.y odd x) q) ≠ 1) :
    ∃ i, q ∈ ((J₁).band i).primes := by
  by_contra! hu
  have hr := (mem_region p T X j q).mp hq
  have hs : q ∉ (P₁).slots := by
    intro hs
    rw [(P₁).read_in_slots r.y odd x hs] at live
    by_cases he : q = x.2.1.val
    · subst q
      exact (by decide : (2:ℕ) ≠ 0) (hw.symm.trans ((P₁).width_zero x.2))
    · exact live (by rw [ite_eq_right he,map_one])
  have far : (P₁).beyond q := ⟨hs,hu⟩
  have he : Tame.read ((P₁).assembled r.y odd x) q = PowerLocal.Split.value r.t q := by
    refine Eq.trans ((P₁).fixed_inertia r.y odd x far _ (Tame.lift_mem q)) ?_
    refine Eq.trans ((P₁).fixed_inertia r.y odd (r.draw ℓ hb expected info) far _
      (Tame.lift_mem q)).symm ?_
    rw [r.original ℓ hb expected info]
    exact (Box.reads_marked p T odd hG r.φ).value q hr.2
  rw [he] at live
  have hq' := (PowerLocal.Split.value_ne_one_iff r.t q).mp
    (fun h => live (by rw [h,map_one]))
  obtain ⟨i,heq,_⟩ := Selection.complete E ℓ T X r.t r.silent.separate hj hq' hr.1 hw live
  exact hu i (show q ∈ region p T X (Selection.index E ℓ T X r.t i).val by rw [heq]; exact hq)


theorem recognize (x : (r.pivot ℓ hb expected info).Draw r.y odd) {j : ℕ} (hj : j ∈ Intervals.indices X) {q : Nat.Primes}
    (hq : q ∈ region p T X j) (hw : width E p q = 2)
    (live : ℓ (Tame.read ((P₁).assembled r.y odd x) q) ≠ 1) :
    ∃ i, ((J₁).band i).primes = region p T X j ∧
      (J₁).sub i = Subgroup.zpowers (Tame.read ((P₁).assembled r.y odd x) q) := by
  obtain ⟨i,hi⟩ := r.must_vary ℓ hb expected info x hj hq hw live
  have he := Box.interval_unique r.silent.large (Selection.index_mem E ℓ T X r.t i)
    hj ((mem_region _ _ _ _ q).mp hi).1 ((mem_region _ _ _ _ q).mp hq).1
  refine ⟨i,congrArg (region p T X) he,?_⟩
  have hr := (P₁).read_in_band r.y odd x i hi
  by_cases h : q = (x.1.1 i).val
  · rw [hr,ite_eq_left h]
    exact (x.1.2 i).property.symm
  exact (live (by rw [hr,ite_eq_right h,map_one])).elim

end Seed
end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.first_le
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.recognize
