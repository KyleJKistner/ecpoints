import Bridge.HaarFiniteJetRetained
import Bridge.PrimeWeightOld

/-!
# The residue character needed for a prefix direction

The arithmetic direction uses the positive character difference.
The group-ring action, separately, uses the inverse exponents.
An equality of absolute residue characters also implies all the
matching tests at places outside the earlier pairs and the new marks.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Statement ECPoints.Curve
open ECPoints.Global ECPoints.Global.RelativeVariety Residues ECPoints.Global.NorthBridge
open Selmer Selmer.Primitive ECPoints.PrimePowerSwitch
open scoped Classical Fin.CommRing ECPoints.Tate Topology

variable {p : Nat.Primes} {k : ℕ} {I T : Type}
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}


open Selmer.SwitchRing.Frame.Arithmetic


open ECPoints.Global.Prime.Excision Marked.FieldModel


open Selmer ContinuousFibre ResidualRows ProjectiveTables SwitchRing.Frame
open ECPoints.Global.Prime

namespace RetainedSites.Pair

variable {S : SwitchSource E χ δ} {B : RetainedSites S} (Q : Pair B)
  (e : Embeddings) (i : I)

def Slope : Prop :=
  ∀ g : GKS (supQ S.sites),
    ZMod.finEquiv p.val (Q.sites.stage.delta e (.ofMul (Prime.project Q.keep g))) =
      residueAt p k (S.changeBy i (.ofMul g))

theorem slope_of_absolute (h : ∀ g : North.GQ,
    ZMod.finEquiv p.val (Q.sites.stage.delta e (.ofMul (π Q.sites.enlarged g))) =
      ZMod.castHom (dvd_pow_self p.val (Nat.succ_ne_zero k)) (ZMod p.val)
        (δ i g).toAdd) : Q.Slope e i := by
  intro g
  obtain ⟨w, rfl⟩ := π_surjective S.sites g
  have he := SwitchSource.value_apply id S.changeBy i (δ := δ) (S.actual i) w
  change S.changeBy i (.ofMul (π S.sites w)) = (coord p k).symm (δ i w).toAdd at he
  rw [show Prime.project Q.keep (π S.sites w) = π Q.sites.enlarged w from π_projection Q.keep w,
    he, h]
  exact (congrArg (ZMod.castHom (dvd_pow_self p.val (Nat.succ_ne_zero k)) (ZMod p.val))
    ((coord p k).apply_symm_apply (δ i w).toAdd)).symm

theorem matched (h : Q.Slope e i) : Q.sites.stage.Matched e := by
  intro v hv h₀ h₁
  apply (ZMod.finEquiv p.val).injective
  have he := h (Prime.loc point S.sites v.val (North.frob v.val))
  rw [Q.fixed v hv h₀ h₁ i, map_zero] at he
  rw [map_zero]
  exact he

theorem slope_cast (h : Q.Slope e i) (R : Type) [CommRing R] [Algebra (ZMod p.val) R]
    (g : GKS (supQ S.sites)) :
    ((Q.sites.stage.delta e (.ofMul (Prime.project Q.keep g))).val : R) =
      ((S.changeBy i (.ofMul g)).val : R) := by
  have hc := congrArg (algebraMap (ZMod p.val) R) (h g)
  have hr := map_natCast (ZMod.finEquiv p.val)
    (Q.sites.stage.delta e (.ofMul (Prime.project Q.keep g))).val
  rw [Fin.cast_val_eq_self] at hr
  rw [hr, residueAt_val, map_natCast, map_natCast] at hc
  exact hc

variable {R : Type} [CommRing R] [Algebra (ZMod p.val) R] [StarRing R]
  [StarRing (ZMod p.val)] [TrivialStar (ZMod p.val)]
  {L : GKS (supQ Q.sites.enlarged) →* Module.End (ZMod p.val) (Leaf p)}
  {G : Diagram (Prime.sites point Q.sites.marks) L (𝓝) (fun _ => 𝓝)}
  {σ : R →ₐ[ZMod p.val] ZMod p.val}
  (A : Prefix.Action point Q.sites.stage G σ) [Finite R] [FiniteDimensional (ZMod p.val) R]
  (odd : 2 < p.val) {n : ℕ} (nil : RingHom.ker σ.toRingHom ^ n = ⊥)
  (short : Constants.Short G (form (ZMod p.val)) (character (Q.sites.keep Q.sites.hp)))
  {d : Type} (x : OldContinuous.Columns A.diagram d)
  [Fintype d] [Fintype Q.sites.enlarged]

theorem direction (h : Q.Slope e i) (g : GKS (supQ S.sites)) :
    (A.weighted_dir odd nil short x e).ψ
        ((A.table odd nil short x).π (Prime.project Q.keep g)) =
      ((S.changeBy i (.ofMul g)).val : R) :=
  (A.weighted_slope odd nil short x e _).trans (Q.slope_cast e i h R g)

end RetainedSites.Pair
end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.slope_of_absolute
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.matched
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.direction
