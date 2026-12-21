import Bridge.CommonHistoryStage

/-!
# Retaining the marked slope when the old support changes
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

namespace RetainedSites.Pair.Cut

variable {S : SwitchSource E χ δ} {B : RetainedSites S} {Q : Pair B} (P : Q.Cut)
  (e : Embeddings) (i : I)


theorem delta_eq (g : GKS (supQ S.sites)) :
    P.sites.stage.delta e (.ofMul (Prime.project P.keep g)) =
      Q.sites.stage.delta e (.ofMul (Prime.project Q.keep g)) := by
  obtain ⟨a,rfl⟩ := π_surjective S.sites g
  rw [show Prime.project P.keep (π S.sites a) = π P.sites.enlarged a from π_projection P.keep a,
      show Prime.project Q.keep (π S.sites a) = π Q.sites.enlarged a from π_projection Q.keep a,
      Prefix.Stage.delta,Prefix.Stage.delta,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,
      Mark.etaAt_π,Mark.etaAt_π,Mark.etaAt_π,Mark.etaAt_π]
  rfl

theorem matched (h : Q.Slope e i) : P.sites.stage.Matched e := by
  intro v hv h₀ h₁
  apply (ZMod.finEquiv p.val).injective
  have he := h (Prime.loc point S.sites v.val (North.frob v.val))
  rw [← P.delta_eq e,P.fixed v hv h₀ h₁ i,map_zero] at he
  rw [map_zero]
  exact he

theorem slope_cast (h : Q.Slope e i) (R : Type) [CommRing R] [Algebra (ZMod p.val) R]
    (g : GKS (supQ S.sites)) :
    ((P.sites.stage.delta e (.ofMul (Prime.project P.keep g))).val : R) =
      ((S.changeBy i (.ofMul g)).val : R) := by
  rw [P.delta_eq]
  exact Q.slope_cast e i h R g

variable {R : Type} [CommRing R] [Algebra (ZMod p.val) R] [StarRing R]
  [StarRing (ZMod p.val)] [TrivialStar (ZMod p.val)]
  {L : GKS (supQ P.sites.enlarged) →* Module.End (ZMod p.val) (Leaf p)}
  {G : Diagram (Prime.sites point P.sites.marks) L (𝓝) (fun _ => 𝓝)}
  {σ : R →ₐ[ZMod p.val] ZMod p.val}
  (A : Prefix.Action point P.sites.stage G σ) [Finite R] [FiniteDimensional (ZMod p.val) R]
  (odd : 2 < p.val) {n : ℕ} (nil : RingHom.ker σ.toRingHom ^ n = ⊥)
  (short : Constants.Short G (form (ZMod p.val)) (character (P.sites.keep P.sites.hp)))
  {d : Type} (x : OldContinuous.Columns A.diagram d)
  [Fintype d] [Fintype P.sites.enlarged]

theorem direction (h : Q.Slope e i) (g : GKS (supQ S.sites)) :
    (A.weighted_dir odd nil short x e).ψ
        ((A.table odd nil short x).π (Prime.project P.keep g)) =
      ((S.changeBy i (.ofMul g)).val : R) :=
  (A.weighted_slope odd nil short x e _).trans (P.slope_cast e i h R g)

end RetainedSites.Pair.Cut
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.matched
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Cut.direction
