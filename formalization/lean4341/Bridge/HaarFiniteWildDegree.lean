import Bridge.HaarFiniteWildChars

/-!
# Removing the unramified part of an abelian character

Subtracting its value on the degree section fixes inertia and kills the
chosen Frobenius. This works for all finite orders simultaneously.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400

namespace ECPoints.Conductor.HaarFinite.Wild
open OAI.NumberTheory.RankCircuits.XL North
open OAI.NumberTheory.Transcendence Arith
open scoped Topology Classical

variable (p : Nat.Primes) {V : Type} [CommGroup V]
local notation "Γ" => GLoc p
local notation "F" => frob p
local notation "D" => Curve.northDegree p

def liftDegree (g : Γ) := ZHat.pow (F) (((D).d g).toAdd)

def normalize (f : (Γ) →* V) : (Γ) →* V where
  toFun g := f g / f (liftDegree p g)
  map_one' := by simp [liftDegree, ZHat.pow_zero]
  map_mul' g h := by
    have e : liftDegree p (g*h) = liftDegree p g * liftDegree p h := by
      unfold liftDegree
      rw [map_mul]
      exact ZHat.pow_add _ _ _
    rw [e, map_mul, map_mul]
    exact mul_div_mul_comm _ _ _ _

theorem normalize_inertia (f : (Γ) →* V) {i : Γ} (hi : i ∈ inertia p) :
    normalize p f i = f i := by
  change f i / f (liftDegree p i) = f i
  simp [liftDegree,(D).trivial.mpr hi,ZHat.pow_zero]

theorem normalize_frob (f : (Γ) →* V) : normalize p f (F) = 1 := by
  change f (F) / f (liftDegree p (F)) = 1
  simp [liftDegree,(D).frob,ZHat.pow_one]

theorem normalize_lc {f : (Γ) →* V} (lc : IsLocallyConstant f) :
    IsLocallyConstant (normalize p f) := by
  have hc : Continuous (liftDegree p) :=
    ZHat.continuous_pow.comp
      (continuous_const.prodMk (continuous_toAdd.comp (D).cont))
  exact lc.div (lc.comp_continuous hc)

theorem restrict_lc {f : (Γ) →* V} (lc : IsLocallyConstant f) :
    IsLocallyConstant f.rangeRestrict := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr (fun g => ?_)
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp lc g] with x hx
  exact Subtype.ext hx

end ECPoints.Conductor.HaarFinite.Wild

#print axioms ECPoints.Conductor.HaarFinite.Wild.normalize_inertia
#print axioms ECPoints.Conductor.HaarFinite.Wild.normalize_frob
#print axioms ECPoints.Conductor.HaarFinite.Wild.restrict_lc
