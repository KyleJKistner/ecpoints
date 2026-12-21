import Bridge.PrimeOldChart
import Bridge.PrimeBasisQuiet

/-!
# Arithmetic data of one prefix

A stage separates the old primes, the new pair, and the remaining
fixed places. The finite recording, marked field, roots, inertia and
scalar trace are all obtained from the data below.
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

structure Stage (p : Nat.Primes) {s : Set Nat.Primes} (M : Marks s) where
  earlier : Set Nat.Primes
  marks : Marks earlier
  keep : earlier ⊆ s
  hp : p ∈ earlier
  fresh₀ : M.q₀.val ∉ earlier
  fresh₁ : M.q₁.val ∉ earlier
  prior : Finset s
  apart : ∀ v : prior, v.val ≠ M.q₀ ∧ v.val ≠ M.q₁
  split : ∀ v, selected M prior v → p.val ∣ v.val.val - 1
  retained : ∀ v ∉ prior, v ≠ M.q₀ → v ≠ M.q₁ → v.val ∈ earlier

variable (A : Stage p M) (e : Embeddings)

def Stage.delta : Additive (GKS (supQ s)) →+ Fin p :=
  Mark.etaAt (A.split M.q₁ (Or.inr (Or.inr rfl))) (amplitude p e M.q₁.val) M.q₁.property -
  Mark.etaAt (A.split M.q₀ (Or.inr (Or.inl rfl))) (amplitude p e M.q₀.val) M.q₀.property

def Stage.Matched : Prop :=
  ∀ v : s, v ∉ A.prior → v ≠ M.q₀ → v ≠ M.q₁ →
    A.delta e (.ofMul (loc point s v.val (North.frob v.val))) = 0

variable {R : Type} [CommRing R] [Algebra (ZMod p) R] [StarRing R]
  [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {ν : GKS (supQ s) →* Module.End (ZMod p) (Leaf p)}
  (G : Diagram (sites e M) ν (𝓝) (fun _ => 𝓝)) (σ : R →ₐ[ZMod p] ZMod p)

structure Action (A : Stage p M) (G : Diagram (sites e M) ν (𝓝) (fun _ => 𝓝))
    (σ : R →ₐ[ZMod p] ZMod p) where
  α : GKS (supQ A.earlier) →* Module.End (ZMod p) (Leaf p)
  proj : ν = α.comp (project A.keep)
  β : GKS (supQ A.earlier) →* Module.End R (Two → R)
  lc : LC₁ (𝓝) β
  fix : Constants.Fixed (restrict e A.marks M A.keep G proj) (Read.inc (ZMod p) R) β
  red : ∀ g x, reduce σ (β g x) = α g (reduce σ x)
  sim : ∀ g x y, (form R).pair (β g x) (β g y) =
    algebraMap (ZMod p) R (character A.hp g) * (form R).pair x y

namespace Action

variable {A e G σ} (B : Action e A G σ)

abbrev base := restrict e A.marks M A.keep G B.proj
abbrev diagram := Constants.diagram B.base (Read.inc (ZMod p) R) B.lc B.fix

omit [StarRing R] [StarRing (ZMod p)] [TrivialStar (ZMod p)] in
theorem cyclo (g : GKS (supQ A.earlier)) :
    line A.hp R g = algebraMap (ZMod p) R (character A.hp g) := rfl

variable [Finite R] {n : ℕ} (nil : RingHom.ker σ.toRingHom ^ n = ⊥)
  (short : Constants.Short G (form (ZMod p)) (character (A.keep A.hp)))

include nil short in
theorem continuous_data : OldContinuous.Data B.diagram (form R) (line A.hp R) :=
  data σ nil A.hp B.red e A.marks B.base B.lc B.fix
    (Constants.restrict_short e A.marks M A.keep G B.proj (project_char A.keep A.hp).symm short) B.sim

end Action
end Prefix
end ECPoints.Global.Prime.Excision
#print axioms ECPoints.Global.Prime.Excision.Prefix.Stage.delta
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.continuous_data
