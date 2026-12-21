import Bridge.PrimeMarkedRecord
import Bridge.PrimeExcisionDual
import Selmer.MixedExcisionMarked

/-!
# Marked endpoint from the arithmetic packet

This instance of the small-support theorem accepts the old chart and
columns and their descent. The marked readings, matches, residue tests
and trace invariants are constructed internally. The only matching test
left here concerns one canonical Frobenius at each active place.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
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
  (Y : Sources.Origin (sources p e M π P.onto P.lc) c C χ)
  (units : ∀ a, red.ρ a ≠ 0 → IsUnit a) (lost : Y.Lost)
  (G : Diagram (sites e M) ν (𝓝) (fun _ => 𝓝))
  {D : Diagram (sites e M) ((Jet.L c (P.direction e R)).comp π) (𝓝) (fun _ => 𝓝)}
  (lift : Y.LocalLift D old)
  (charts : Chart.Family red.jet (JetRing.m red.ρ.toRingHom)
    (Jet.form f) ((Jet.chi c).comp π) f₀ ((P.roots.χ P.model.action).comp π) D G)
  (dual : Duality e M G f₀ (P.trace e hp odd))
  {Lbase : Δ →* Module.End (ZMod p) (Leaf p)} {C₀ : Diagram A₀ Lbase N₀ O₀}
  (base : Chart.Family red.p (RingHom.ker red.ρ.toRingHom) f χ f₀
    (red.ρ.toMonoidHom.comp χ) C C₀)
  (one : Classes (RingHom.ker red.ρ.toRingHom) C.differential₀ C.differential₁ Y.x.linear)
  (desc : OldContinuous.Descent C₀ G Y.π)

include atPrime quiet fix units lost lift charts dual base one desc in
theorem endpoint (nondeg : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0) :
    letI := JetRing.maximal_alg red.ρ
    ActionSwitch.Endpoint D (Jet.form f) (P.trace e hp odd) (JetRing.m red.ρ.toRingHom)
      (fun j g => Jet.incl R (Y.x.global (Y.π g) j))
      (Sources.target (P.places e) (P.multiplier hp scal) (Arithmetic.two_ne_zero odd)) := by
  let X := sources p e M π P.onto P.lc
  let : ∀ v, FiniteDimensional (ZMod p) (HAt X.full ν X.O v) := dual.finite
  let res := P.residue e E red atPrime quiet
  let r := Y.residual red units res lost
  let mat := P.matching e fix
  let inv := P.invariants e hp odd (P.multiplier hp scal) r ((P.marks e).fixed_of_match mat)
  exact Y.endpoint_of_descent red (P.marks e) (P.multiplier hp scal) units res lost mat
    G lift charts inv base one desc (Arithmetic.two_ne_zero odd) nondeg dual.dims dual.dual
    dual.pt dual.globalDual dual.topDual (dual.cd charts.residualTail)

end Packet
end FieldModel
end ECPoints.Global.Prime.Excision.Marked

#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Packet.endpoint
