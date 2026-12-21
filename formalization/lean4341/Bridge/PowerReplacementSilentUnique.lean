import Bridge.PowerReplacementSilentRecognize
import Bridge.PowerReplacementSilentOverlap

/-!
# Every mark belongs to at most one distinct cell

This applies also when the mark itself is exceptional. The witness
conditions are imposed only on the two original reference marks.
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

variable (x : (r.pivot ℓ hb expected info).Draw r.y odd)

variable (s : Seed E p odd hG T C X)
local notation "P₂" => pivot s ℓ hb expected info
local notation "J₂" => data s ℓ hb expected
variable (w : (s.pivot ℓ hb expected info).Draw s.y odd)
  (eq : (r.pivot ℓ hb expected info).assembled r.y odd x = (s.pivot ℓ hb expected info).assembled s.y odd w)

include eq in
theorem before : r.silent.first.val ≤ s.silent.first.val := by
  have hq := (Finset.mem_filter.mp w.2.1.property).1
  apply r.first_le ℓ hb expected info x (Box.occupied_subset X s.t s.silent.first.property)
    (q := w.2.1.val) hq ((P₂).width_zero w.2)
  rw [eq,(P₂).silent_read s.y odd w]
  exact w.2.2.property

include eq in
theorem covers (j : Fin (s.count ℓ)) :
    ∃ i, ((J₂).band j).primes = ((J₁).band i).primes ∧ (J₂).sub j = (J₁).sub i := by
  let q := (w.1.1 j).val
  have hq : q ∈ region p T X (Selection.index E ℓ T X s.t j).val :=
    (J₂).place_inside s.y odd ((P₂).core s.y odd w) j
  have hw : width E p q = 2 := (J₂).place_wide s.y odd ((P₂).core s.y odd w) j
  have hr : Tame.read ((P₁).assembled r.y odd x) q = (w.1.2 j).val :=
    (congrArg (fun a => Tame.read a q) eq).trans ((P₂).slot_read s.y odd w j)
  have live : ℓ (Tame.read ((P₁).assembled r.y odd x) q) ≠ 1 := by
    rw [hr]
    exact Choice.nontrivial p d _ (((J₂).info j).project (w.1.2 j))
  obtain ⟨i,hi,hg⟩ := r.recognize ℓ hb expected info x
    (Selection.index_mem E ℓ T X s.t j) hq hw live
  exact ⟨i,hi.symm,(w.1.2 j).property.symm.trans
    ((congrArg Subgroup.zpowers hr.symm).trans hg.symm)⟩

include eq in
theorem pattern : (P₁).Pattern (P₂) := by
  refine ⟨?_,rfl,s.covers ℓ hb expected info w r x eq.symm,
    r.covers ℓ hb expected info x s w eq⟩
  exact congrArg (region p T X) (le_antisymm (r.before ℓ hb expected info x s w eq)
    (s.before ℓ hb expected info w r x eq.symm))

def cell : ↥(MarkedSpace G X) → Prop := (P₁).keep r.y odd X

theorem unique (φ : ↥(MarkedSpace G X)) (hr : r.cell ℓ hb expected info φ)
    (hs : s.cell ℓ hb expected info φ) :
    r.cell ℓ hb expected info = s.cell ℓ hb expected info := by
  obtain ⟨u,hu⟩ := hr
  obtain ⟨v,hv⟩ := hs
  have h := hu.trans hv.symm
  exact (r.pattern ℓ hb expected info u s v h).cell_eq r.y s.y odd h hG X

end Seed
end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.pattern
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.unique
