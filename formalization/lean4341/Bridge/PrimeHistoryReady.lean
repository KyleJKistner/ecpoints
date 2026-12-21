import Bridge.PrimeHistoryAction
import Bridge.PrimeHistoryTransport

/-!
# Symmetry and silence of the actual recorded table
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 690000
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


variable [Fintype d] [Fintype s]
  (e : Embeddings) (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (atPrime : ∀ v : Nat.Primes, ν.comp (loc point s v) = localRep E p v)
  (quiet : ∀ v : s, selected M A.prior v → Quiet E p v.val)

local notation "J" => table B odd nil short x
local notation "P" => record B odd nil short x
local notation "Y" => source B odd nil short x
local notation "rr" => reduction B odd nil short x


local notation "τ" => auxiliary M (Stage.prior A) (Stage.keep A (Stage.hp A))
local notation "cc" => cyclo (A := A) (R := R)
local notation "DD" => continuous_data B nil short
variable (U : Finset A.earlier)
  (hu : U.map (old A.keep) = A.prior)

include atPrime quiet hu in
theorem history_ready :
    (B.history odd nil short x U).Symmetric ∧
      ∀ v, selected M A.prior v →
        (B.history odd nil short x U).Silent (History.frobenius A.earlier v.val) := by
  let := B.finite odd nil short x
  let res := (P).residue point E (rr) atPrime quiet
  let r := (Y).residual (rr) (units σ nil) res (B.lost odd nil short x)
  let eqχ := B.multiplier odd nil short x
  have data := ((P).places point).old_data (algebraMap (ZMod p) R) (J).descend eqχ r
  have sym := joint_symmetric point A.marks A.keep A.hp odd B.diagram cc DD x τ
  have align := History.alignment A.marks A.hp odd B.diagram cc DD x A.keep τ
  let w := History.uncorrected A.marks A.hp odd B.diagram cc DD x
  refine ⟨History.symmetric_of_packet (P) eqχ (Arithmetic.two_ne_zero odd) sym data
    A.keep A.hp hu w cc align,fun v hv => ?_⟩
  have hs := ((P).places point).silent (algebraMap (ZMod p) R) (J).descend eqχ r v hv
  exact History.silent_of_packet (V := U) A.keep A.hp w cc align v.val hs

end Action
end Prefix
end ECPoints.Global.Prime.Excision
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.history_ready
