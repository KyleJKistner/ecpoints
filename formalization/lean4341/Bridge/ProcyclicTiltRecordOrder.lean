import Bridge.ProcyclicTiltRecordFactors
import Bridge.PowerLocalPivot
import Bridge.PowerLocalNext

/-!
# The projected character follows the actual inertia sizes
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

variable {G : Type} [CommGroup G] [Fintype G] {p : Nat.Primes} {m : ℕ}

namespace Slots
variable (L : Slots p m) (hG : IsPGroup p.val G) (φ : MarkedExt G)
local notation "χ₀" => L.part hG φ
local notation "b₀" => L.base hG φ

variable (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))

def power (i : Fin m) := Pivot.degree p d π (inertiaType φ (L.prime i))

theorem project :
    π.comp φ.val = π.comp (b₀) * ∏ i, π.comp ((χ₀) i) := by
  apply MonoidHom.ext
  intro z
  have e := DFunLike.congr_fun (L.assemble hG φ) z
  simp only [MonoidHom.mul_apply,MonoidHom.finsetProd_apply] at e
  simp only [MonoidHom.mul_apply,MonoidHom.comp_apply,MonoidHom.finsetProd_apply]
  exact (congrArg π e).trans (by rw [map_mul,map_prod])

def build (ord : Antitone (L.power φ d π)) :
    Schedule p d (π.comp φ.val) (Fin m) where
  place := L.prime
  distinct := L.distinct
  seed := π.comp (b₀)
  factor := fun i => π.comp ((χ₀) i)
  seed_lc := (L.continuous_base hG φ).comp π
  factor_lc := fun i => (L.continuous_part hG φ i).comp π
  off := fun i g hg => by rw [MonoidHom.comp_apply,L.old_clear hG φ i g hg,map_one]
  supported := fun i q hq g hg => by
    rw [MonoidHom.comp_apply,L.support_part hG φ i q hq g hg,map_one]
  total := L.project hG φ d π
  degree := L.power φ d π
  decreasing := ord
  size := fun i => by rw [Pivot.image,Pivot.card_map]; rfl

theorem seed_sub (ord : Antitone (L.power φ d π)) {q : Nat.Primes}
    (h : MarkedData.ramified q (L.build hG φ d π ord).seed) :
    q ∉ Set.range L.prime ∧ MarkedData.ramified q (π.comp φ.val) := by
  obtain ⟨g,hg,hne⟩ := h
  have ex : q ∉ Set.range L.prime := by
    rintro ⟨i,rfl⟩
    exact hne ((L.build hG φ d π ord).off i g hg)
  refine ⟨ex,g,hg,?_⟩
  rw [MonoidHom.comp_apply,(L.build hG φ d π ord).off_schedule ex g hg]
  exact hne

end Slots

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.Slots.project
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.Slots.build
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.Slots.seed_sub
