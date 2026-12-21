import Bridge.ProcyclicTiltRecordFactors
import Bridge.PowerLocalCyclFix

/-!
# Cyclotomic modulus divisibility for actual characters and marked supports
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000

variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

include hp hG in
/-- This applies also to a prefix character which need not be surjective. -/
theorem conductor_dvd (f : GQ →* G) (hc : IsLocallyConstant f) {n : ℕ}
    (hn : Admits f n) :
    kwConductor (IntermediateField.fixedField f.ker) ∣ n := by
  let f₀ : Characters G n := ⟨f,hc,n,hn,le_rfl⟩
  obtain ⟨⟨w,x⟩,hx⟩ := (allEquiv p hp hG n).surjective f₀
  have e : combine w x = f := congrArg (fun y : Characters G n => y.val) hx
  rw [← e,exact_conductor]
  exact (combine_admits w x hn.1).mp (by rwa [e])

variable (φ : MarkedExt G)
local notation "N₂" => kwConductor (fixedField φ)

include hp hG in
theorem marked_modulus : Admits φ.val (N₂) := by
  obtain ⟨m,hm,hk⟩ := Patching.marked_kw p hp hG φ
  have h : 0 < (N₂) ∧ fixedField φ ≤ cyclotomicSubfield (N₂) :=
    Nat.sInf_mem (s := {d : ℕ | 0 < d ∧ fixedField φ ≤ cyclotomicSubfield d}) ⟨m,hm,hk⟩
  refine ⟨h.1,?_⟩
  rw [← fixingSubgroup_fixedField_eq_ker φ]
  exact IntermediateField.fixingSubgroup_antitone h.2

include hp hG in
theorem marked_divisor {q : Nat.Primes} (ram : MarkedData.ramified q φ.val) :
    q.val ∣ (N₂) := by
  obtain ⟨g,hg,hn⟩ := ram
  obtain ⟨pos,ker⟩ := marked_modulus p hp hG φ
  by_contra h
  have he : q.val ∉ (N₂).primeFactors := fun z => h (Nat.dvd_of_mem_primeFactors z)
  rw [← ker_cyclModMap_eq_fixingSubgroup pos] at ker
  exact hn (MonoidHom.mem_ker.mp (ker (MonoidHom.mem_ker.mpr
    (cyclModMap_loc_inertia_eq_one_of_not_mem _ he hg))))

include hp hG in
theorem project_divisor {q : Nat.Primes} {H : Type} [CommGroup H] (π : G →* H)
    (ram : MarkedData.ramified q (π.comp φ.val)) : q.val ∣ (N₂) := by
  obtain ⟨g,hg,hn⟩ := ram
  refine marked_divisor p hp hG φ ⟨g,hg,fun h => hn ?_⟩
  exact (congrArg π h).trans (map_one π)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.conductor_dvd
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.marked_modulus
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.marked_divisor
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.project_divisor
