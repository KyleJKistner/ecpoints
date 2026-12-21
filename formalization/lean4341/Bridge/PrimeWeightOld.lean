import Bridge.PrimeWeightFrame
import Bridge.PrimeOldEndpoint

/-!
# Prefix comparison with independently variable coefficients

Both weighted coordinates are evaluated on the same finite previous
record. The residual and coefficient diagrams stay at point.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

open Selmer.ContinuousFibre
open Selmer.ResidualRows
open Selmer.Frobenius

open Selmer.LocalQuotient Selmer.ActionSwitch
open Selmer.KummerAction Selmer.OldPrimes
open ECPoints.Curve ECPoints.Global.NorthBridge
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open scoped ECPoints.Tate

namespace Prefix
open Selmer.ProjectiveTables Selmer.SwitchRing Selmer.SwitchRing.Frame Normalize Matrix

open Marked.FieldModel

variable {p : Nat.Primes} {s : Set Nat.Primes} {M : Marks s}


variable {A : Stage p M} {R : Type}
  [CommRing R] [Algebra (ZMod p) R] [StarRing R]
  [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {ν : GKS (supQ s) →* Module.End (ZMod p) (Leaf p)}
  {G : Diagram (sites point M) ν (𝓝) (fun _ => 𝓝)} {σ : R →ₐ[ZMod p] ZMod p}

namespace Action

variable (B : Action point A G σ) [Finite R] [FiniteDimensional (ZMod p) R]
  (odd : 2 < p.val) {n : ℕ} (nil : RingHom.ker σ.toRingHom ^ n = ⊥)
  (short : Constants.Short G (form (ZMod p)) (character (A.keep A.hp)))
  {d : Type} (x : OldContinuous.Columns B.diagram d)


variable [Fintype d] [Fintype s] [DecidableEq d] [DecidableEq s]
  (e : Embeddings) (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (atPrime : ∀ v : Nat.Primes, ν.comp (loc point s v) = localRep E p v)
  (quiet : ∀ v : s, selected M A.prior v → Quiet E p v.val)
  (fix : A.Matched e)
  (dims : ∀ v, finrank (ZMod p) (HAt (sites point M) ν (fun _ => 𝓝) v) ≤
      2 * finrank (ZMod p) (positiveAt G v))

local notation "J" => table B odd nil short x
local notation "P" => record B odd nil short x
local notation "Y" => source B odd nil short x
local notation "rr" => reduction B odd nil short x

abbrev weighted_dir :=
  letI := B.finite odd nil short x
  (P).weighted e R

omit [DecidableEq d] [DecidableEq s] in
theorem weighted_slope (g : GKS (supQ s)) :
    (B.weighted_dir odd nil short x e).ψ ((J).π g) =
      ((A.delta e (.ofMul g)).val : R) := by
  let := B.finite odd nil short x
  exact (P).weighted_slope e R g

abbrev weighted_target :=
  letI := B.finite odd nil short x
  Weight.target ((P).places point) (B.multiplier odd nil short x)
    (Arithmetic.two_ne_zero odd) (weights p e)

local notation "dd" => weighted_dir B odd nil short x e
local notation "Z" => weighted_target B odd nil short x e

include atPrime quiet fix dims in
theorem weighted_endpoint (basis : GlobalBasis G (B.lifted x))
    (good : Constants.Fixed G (Read.sectionJet (ZMod p) R)
      ((Jet.L (J).descend (dd)).comp (J).π)) :
    letI := JetRing.maximal_alg σ
    ActionSwitch.Endpoint
      (Constants.jet_diagram G (Read.inc (ZMod p) R) (P).lc (dd) good)
      (Jet.form (form R)) ((P).trace point (A.keep A.hp) odd) (JetRing.m σ.toRingHom)
      (B.columns x) (Z) := by
  let := B.finite odd nil short x
  exact (P).weighted_frame e (A.keep A.hp) odd E (rr) (fun _ _ => rfl)
    atPrime quiet (B.scale odd nil short x) fix G short dims A.marks A.keep B.proj
    B.lc B.fix (Y) rfl A.retained (units σ nil) (B.lost odd nil short x)
    nil basis good

end Action
end Prefix
end ECPoints.Global.Prime.Excision
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.weighted_slope
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.weighted_endpoint
