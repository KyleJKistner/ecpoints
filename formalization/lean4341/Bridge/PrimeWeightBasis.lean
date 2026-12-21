import Bridge.PrimeWeightNormalize
import Bridge.PrimeWeightFinite
import Bridge.PrimeMarkedBasis

/-!
# A weighted endpoint at fixed local embeddings

The two original, canonically normalized primes are retained. Their
amplitudes may be chosen independently subject only to matching at
the unmarked fixed primes.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Marked
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}


open ECPoints.Global.NorthBridge Selmer.KummerAction
open Selmer.CochainLift Selmer.ActionSwitch
variable {Γ F : Type} [Field F] [Group Γ]
  {π : GKS (supQ s) →* Γ} {D : Roots (ZMod p) F} {L : Γ →* (F →+* F)}

open NumberField
namespace FieldModel
variable {q : Nat.Primes}

variable {M : Marks s} {old : Finset s}

namespace Packet
variable (P : Packet π p M old) (e : Embeddings)

open Selmer.Frobenius Selmer.ResidualRows
open Selmer.ContinuousFibre Selmer.ResidualSplitting Selmer.ProjectiveTables
open ECPoints.Curve
open scoped ECPoints.Tate Selmer.Pairing

variable {R W d : Type} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  [AddCommGroup W] [Module R W] {f : Translation.Form R W}
  {c : Cochain f Γ d} (hp : p ∈ s) (odd : 2 < p.val)
  [Fintype s] [DecidableEq s] [Fintype d] [DecidableEq d] [Finite Γ]
  [Finite R] [Finite W] [Module.Free R W] [Module.Finite R W]
  [FiniteDimensional (ZMod p) R]
  (E : WeierstrassCurve ℚ) [E.IsElliptic] [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {f₀ : Translation.Form (ZMod p) (Leaf p)}
  {ν : GKS (supQ s) →* Module.End (ZMod p) (Leaf p)}
  (red : JetReduction c π f₀ ν)
  (atPrime : ∀ v : Nat.Primes, ν.comp (loc point s v) = localRep E p v)
  (quiet : ∀ v : s, selected M old v → Quiet E p v.val)
  (scal : ∀ g, c.χ (π g) = algebraMap (ZMod p) R (character hp g))
  (fix : ∀ v : s, v ∉ old → v ≠ M.q₀ → v ≠ M.q₁ →
      P.delta e (.ofMul (loc point s v.val (North.frob v.val))) = 0)
  {Δ S₀ : Type} [Group Δ] {N₀ : Δ → Filter Δ} {A₀ : Sites Δ S₀}
  {O₀ : ∀ v, A₀.D v → Filter (A₀.D v)} {Lold : Δ →* Module.End R W}
  {C : Diagram A₀ Lold N₀ O₀} {χ : Δ →* R}
  (Y : Sources.Origin (sources p point M π P.onto P.lc) c C χ)
  (units : ∀ a, red.ρ a ≠ 0 → IsUnit a) (lost : Y.Lost)
  (G : Diagram (sites point M) ν (𝓝) (fun _ => 𝓝))
  {D : Diagram (sites point M) ((Jet.L c (P.weighted e R)).comp π) (𝓝) (fun _ => 𝓝)}
  (lift : Y.LocalLift D old)
  (charts : Chart.Family red.jet (JetRing.m red.ρ.toRingHom)
    (Jet.form f) ((Jet.chi c).comp π) f₀ ((P.roots.χ P.model.action).comp π) D G)
  (dual : Duality point M G f₀ (P.trace point hp odd))

  (basis : GlobalBasis G (Y.liftedColumns red))

open Selmer.OldPrimes

include atPrime quiet fix units lost lift charts dual basis in
theorem weighted_basis (nondeg : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0) :
    letI := JetRing.maximal_alg red.ρ
    ActionSwitch.Endpoint D (Jet.form f) (P.trace point hp odd) (JetRing.m red.ρ.toRingHom)
      (fun j g => Jet.incl R (Y.x.global (Y.π g) j))
      (Weight.target (P.places point) (P.multiplier hp scal) (Arithmetic.two_ne_zero odd) (weights p e)) := by
  let X := sources p point M π P.onto P.lc
  let : ∀ v, FiniteDimensional (ZMod p) (HAt X.full ν X.O v) := dual.finite
  let res := P.residue point E red atPrime quiet
  let r := Y.residual red units res lost
  let eqχ := P.multiplier hp scal
  have b : GlobalBasis G (globalColumns (s := X.joint) red) := by
    rw [Y.lifted_eq red]
    exact basis
  have hx : (fun j g => Jet.incl R (c.x (π g) j)) =
      fun j g => Jet.incl R (Y.x.global (Y.π g) j) :=
    funext fun j => funext fun g => congrArg (Jet.incl R) (Y.global g j)
  let := JetRing.maximal_alg red.ρ
  rw [← hx]
  exact Weight.endpoint X (P.marks point) (P.frame e) eqχ r (P.matched e fix)
    (Y.atFixed lift) (P.normalized_first hp odd) (P.normalized_second hp odd)
    red G charts (Arithmetic.two_ne_zero odd) units nondeg dual.dims dual.dual
    dual.pt dual.globalDual dual.topDual (dual.cd charts.residualTail) b

end Packet
end FieldModel
end ECPoints.Global.Prime.Excision.Marked
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Packet.weighted_basis
