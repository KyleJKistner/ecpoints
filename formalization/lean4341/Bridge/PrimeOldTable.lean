import Bridge.PrimeOldStage

/-!
# The old finite table and its arithmetic marked field

The recording is a function of the old action and columns, the two
marks and the old radical list. No choice of an ambient Galois field,
an action on roots, residual charts or representatives is used here.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 990000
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

local notation "τ" => auxiliary M (Stage.prior A) (Stage.keep A (Stage.hp A))
local notation "cc" => cyclo (A := A) (R := R)
local notation "DD" => continuous_data B nil short

abbrev table := joint e A.marks A.keep A.hp odd B.diagram cc DD x τ

local notation "J" => table B odd nil short x

variable [Fintype d] [Fintype s]

include B in
theorem finite : Finite (J).Q :=
  joint_finite e A.marks A.keep A.hp odd B.diagram cc DD x τ

theorem record : Packet (J).π p M A.prior :=
  packet e A.marks M A.keep A.hp odd B.diagram cc DD x A.prior A.apart A.split

local notation "P" => record B odd nil short x
local notation "ll" => auxiliary_lc M (Stage.prior A) (Stage.keep A (Stage.hp A))

abbrev source : Sources.Origin (sources p e M (J).π (P).onto (P).lc)
    (J).descend B.diagram (line A.hp R) :=
  origin e A.marks M A.keep A.hp odd B.diagram cc DD x τ ll

theorem lost : (B.source odd nil short x).Lost :=
  Excision.lost e A.marks M A.keep A.hp odd B.diagram cc DD x τ ll A.fresh₀ A.fresh₁

abbrev reduction : JetReduction (J).descend (J).π (form (ZMod p)) ν :=
  {
    ρ := σ
    p := reduce σ
    surj := fun a => ⟨_,back σ a⟩
    kernel := kernel σ
    act := by
      intro g w
      rw [(joint_table e A.marks A.keep A.hp odd B.diagram cc DD x τ g).1,
        B.red]
      exact LinearMap.congr_fun (DFunLike.congr_fun B.proj g).symm _
    pair := (transition σ nil A.hp B.red).pair
  }

omit [Fintype d] [Fintype s] in
theorem scale (g : GKS (supQ s)) :
    (J).descend.χ ((J).π g) =
      algebraMap (ZMod p) R (character (A.keep A.hp) g) :=
  joint_scale e A.marks M A.keep A.hp odd B.diagram cc DD x A.prior g

omit [Fintype d] [Fintype s] in
theorem apply (g : GKS (supQ s)) :
    (J).descend.L ((J).π g) = B.β (project A.keep g) :=
  (joint_table e A.marks A.keep A.hp odd B.diagram cc DD x τ g).1

abbrev multiplier := (P).multiplier (A.keep A.hp) (B.scale odd nil short x)

abbrev dir :=
  letI := B.finite odd nil short x
  (P).direction e R

theorem slope (g : GKS (supQ s)) :
    (B.dir odd nil short x).ψ ((J).π g) =
      ((A.delta e (.ofMul g)).val : R) := by
  let := B.finite odd nil short x
  exact (P).slope e R g

abbrev target :=
  letI := B.finite odd nil short x
  Sources.target ((P).places e) (B.multiplier odd nil short x) (Arithmetic.two_ne_zero odd)

end Action
end Prefix
end ECPoints.Global.Prime.Excision
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.finite
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.record
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.source
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.lost
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.reduction
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.scale
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.apply
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.slope
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.target
