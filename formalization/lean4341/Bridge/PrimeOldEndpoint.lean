import Bridge.PrimeOldTable

/-!
# Arithmetic marked endpoint for an actual old action

This is the smaller-support input to the matrix comparison. The rows of
the ordinary Selmer basis are the reductions of the given old columns.
All cochains, traces and correction terms use a single finite recording.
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


variable {e : Embeddings} {A : Stage p M} {R : Type}
  [CommRing R] [Algebra (ZMod p) R] [StarRing R]
  [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {ν : GKS (supQ s) →* Module.End (ZMod p) (Leaf p)}
  {G : Diagram (sites e M) ν (𝓝) (fun _ => 𝓝)} {σ : R →ₐ[ZMod p] ZMod p}

namespace Action

variable (B : Action e A G σ) [Finite R] [FiniteDimensional (ZMod p) R]
  (odd : 2 < p.val) {n : ℕ} (nil : RingHom.ker σ.toRingHom ^ n = ⊥)
  (short : Constants.Short G (form (ZMod p)) (character (A.keep A.hp)))
  {d : Type} (x : OldContinuous.Columns B.diagram d)


variable [Fintype d] [Fintype s] [DecidableEq d] [DecidableEq s]
  (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (atPrime : ∀ v : Nat.Primes, ν.comp (loc point s v) = localRep E p v)
  (quiet : ∀ v : s, selected M A.prior v → Quiet E p v.val)
  (fix : A.Matched e)
  (dims : ∀ v, finrank (ZMod p) (HAt (sites e M) ν (fun _ => 𝓝) v) ≤
      2 * finrank (ZMod p) (positiveAt G v))

local notation "J" => table B odd nil short x
local notation "P" => record B odd nil short x
local notation "Y" => source B odd nil short x
local notation "rr" => reduction B odd nil short x
local notation "dd" => dir B odd nil short x
local notation "Z" => target B odd nil short x

abbrev rows (i : d) (g : GKS (supQ s)) :=
  reduce σ (x.global (project A.keep g) i)

abbrev lifted : (d → ZMod p) →ₗ[ZMod p] (GKS (supQ s) → Leaf p) :=
  (Pi.basisFun (ZMod p) d).constr (ZMod p) (B.rows x)

omit [Finite R] [FiniteDimensional (ZMod p) R] [Fintype s] [DecidableEq s]
  [StarRing (ZMod p)] [TrivialStar (ZMod p)] in
theorem lifted_single (i : d) :
    B.lifted x (Pi.single i 1) = B.rows x i := by
  rw [← Pi.basisFun_apply,lifted,Basis.constr_basis]

abbrev columns (i : d) (g : GKS (supQ s)) :=
  Jet.incl R (x.global (project A.keep g) i)

include atPrime quiet fix dims in
theorem endpoint (basis : GlobalBasis G (B.lifted x))
    (good : Constants.Fixed G (Read.sectionJet (ZMod p) R)
      ((Jet.L (J).descend (dd)).comp (J).π)) :
    letI := JetRing.maximal_alg σ
    ActionSwitch.Endpoint
      (Constants.jet_diagram G (Read.inc (ZMod p) R) (P).lc (dd) good)
      (Jet.form (form R)) ((P).trace e (A.keep A.hp) odd) (JetRing.m σ.toRingHom)
      (B.columns x) (Z) := by
  let := B.finite odd nil short x
  exact (P).endpoint_frame e (A.keep A.hp) odd E (rr) (fun _ _ => rfl)
    atPrime quiet (B.scale odd nil short x) fix G short dims A.marks A.keep B.proj
    B.lc B.fix (Y) rfl A.retained (units σ nil) (B.lost odd nil short x)
    nil basis good

end Action
end Prefix
end ECPoints.Global.Prime.Excision
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.lifted_single
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.endpoint
