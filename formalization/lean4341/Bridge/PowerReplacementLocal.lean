import Bridge.PowerReplacementExists

/-!
# Independent local labels

Given a prescribed inertia character, one arithmetic Frobenius value
specifies its entire continuous extension. A local unramified correction
constructs that extension. The use of profinite powers also works at p.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 180000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge

open OAI.NumberTheory.Transcendence (ZHat)
variable {A : Type} [CommGroup A] [Finite A] (v : Nat.Primes) (t : A)

def unram : GLoc v →* A :=
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  (ZHat.powHom t).comp (northDegree v).d

theorem unram_lc : IsLocallyConstant (unram v t) := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  exact (IsLocallyConstant.iff_continuous _).mpr
    ((ZHat.continuous_powHom t).comp (northDegree v).cont)

theorem unram_frob : unram v t (North.frob v) = t := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  change ZHat.powHom t ((northDegree v).d (North.frob v)) = t
  rw [(northDegree v).frob,ZHat.powHom_ofAdd,ZHat.pow_one]

theorem unram_inertia (g : GLoc v) (hg : g ∈ inertia v) : unram v t g = 1 := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  change ZHat.powHom t ((northDegree v).d g) = 1
  rw [(northDegree v).trivial.mpr hg,map_one]

omit [Finite A] in
theorem local_ext {a b : GLoc v →* A} (ha : IsLocallyConstant a) (hb : IsLocallyConstant b)
    (inertial : ∀ g ∈ inertia v, a g = b g) (e : a (North.frob v) = b (North.frob v)) :
    a = b := by
  apply MonoidHom.ext
  apply (northDegree v).extension ha hb
  intro n i hi
  rw [map_mul,map_mul,map_pow,map_pow,inertial i hi,e]

variable (α : GQ →* A) (lcα : IsLocallyConstant α)

/-- Keep the inertia restriction of α and assign the final label t. -/
def withLabel : GLoc v →* A :=
  α.comp (North.loc v) * unram v (t / α (Frob v))

include lcα in
theorem withLabel_lc : IsLocallyConstant (withLabel v t α) :=
  ((lcα.comp_continuous (continuous_loc v)).prodMk (unram_lc v _)).comp
    (fun x => x.1 * x.2)

theorem withLabel_frob : withLabel v t α (North.frob v) = t := by
  rw [withLabel,MonoidHom.mul_apply,unram_frob,MonoidHom.comp_apply,Frob,mul_div_cancel]

theorem withLabel_inertia (g : GLoc v) (hg : g ∈ inertia v) :
    withLabel v t α g = α (North.loc v g) := by
  rw [withLabel,MonoidHom.mul_apply,unram_inertia _ _ g hg,mul_one]
  rfl

include lcα in
theorem withLabel_unique (a : GLoc v →* A) (ha : IsLocallyConstant a)
    (inertial : ∀ g ∈ inertia v, a g = α (North.loc v g)) (e : a (North.frob v) = t) :
    a = withLabel v t α :=
  local_ext v ha (withLabel_lc v t α lcα)
    (fun g hg => (inertial g hg).trans (withLabel_inertia v t α g hg).symm)
    (e.trans (withLabel_frob v t α).symm)

end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.withLabel_lc
#print axioms ECPoints.PowerLocal.Replacement.withLabel_inertia
#print axioms ECPoints.PowerLocal.Replacement.withLabel_unique
