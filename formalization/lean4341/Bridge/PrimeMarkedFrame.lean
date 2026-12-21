import Bridge.PrimeMarkedBasis
import Bridge.PrimeFixedLift
import Bridge.PrimeFixedFrame

/-!
# Marked computation with fixed active local conditions

The old diagram is obtained by adjoining coefficients to the restricted
positive terms. Arithmetic duality, the jet charts and the entire local
lift are supplied in the theorem.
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


open Selmer.SwitchRing Selmer.SwitchRing.Frame Normalize Matrix

variable {R d : Type} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  {c : Cochain (form R) Γ d} (hp : p ∈ s) (odd : 2 < p.val)
  [Fintype s] [DecidableEq s] [Fintype d] [DecidableEq d] [Finite Γ]
  [Finite R] [FiniteDimensional (ZMod p) R]
  (E : WeierstrassCurve ℚ) [E.IsElliptic] [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {ν : GKS (supQ s) →* Module.End (ZMod p) (Leaf p)}
  (red : JetReduction c π (form (ZMod p)) ν)
  (pr : ∀ x l, red.p x l = red.ρ (x l))
  (atPrime : ∀ v : Nat.Primes, ν.comp (loc point s v) = localRep E p v)
  (quiet : ∀ v : s, selected M old v → Quiet E p v.val)
  (scal : ∀ g, c.χ (π g) = algebraMap (ZMod p) R (character hp g))
  (fix : ∀ v : s, v ∉ old → v ≠ M.q₀ → v ≠ M.q₁ →
      P.delta e (.ofMul (loc point s v.val (North.frob v.val))) = 0)
  (G : Diagram (sites e M) ν (𝓝) (fun _ => 𝓝))
  (short : Constants.Short G (form (ZMod p)) (character hp))
  (dims : ∀ v, finrank (ZMod p) (HAt (sites e M) ν (fun _ => 𝓝) v) ≤
      2 * finrank (ZMod p) (positiveAt G v))
  (L₀ : Marks t) (j : t ⊆ s)
  {μ : GKS (supQ t) →* Module.End (ZMod p) (Leaf p)}
  (act : ν = μ.comp (project j))
  {β : GKS (supQ t) →* Module.End R (Two → R)}
  (hc : LC₁ (𝓝) β)
  (fixed : Constants.Fixed (restrict e L₀ M j G act) (Read.inc (ZMod p) R) β)
  {χ : GKS (supQ t) →* R}
  (Y : Sources.Origin (sources p e M π P.onto P.lc) c
    (Constants.diagram (restrict e L₀ M j G act) (Read.inc (ZMod p) R) hc fixed) χ)
  (proj : Y.π = project j)
  (retained : ∀ v ∉ old, v ≠ M.q₀ → v ≠ M.q₁ → v.val ∈ t)
  (units : ∀ a, red.ρ a ≠ 0 → IsUnit a) (lost : Y.Lost)
  {n : ℕ} (nil : RingHom.ker red.ρ.toRingHom ^ n = ⊥)
  (basis : GlobalBasis G (Y.liftedColumns red))
  (good : Constants.Fixed G (Read.sectionJet (ZMod p) R)
    ((Jet.L c (P.direction e R)).comp π))

include pr atPrime quiet fix short dims proj retained units lost nil basis in
theorem endpoint_frame :
    letI := JetRing.maximal_alg red.ρ
    ActionSwitch.Endpoint
      (Constants.jet_diagram G (Read.inc (ZMod p) R) P.lc (P.direction e R) good)
      (Jet.form (form R)) (P.trace e hp odd) (JetRing.m red.ρ.toRingHom)
      (fun j g => Jet.incl R (Y.x.global (Y.π g) j))
      (Sources.target (P.places e) (P.multiplier hp scal) (Arithmetic.two_ne_zero odd)) := by
  have eq := P.realize.line hp
  have qs := quiet M.q₀ (Or.inr (Or.inl rfl))
  have none (x : Leaf p) (h : ∀ g, ν g x = x) : x = 0 :=
    silent e E atPrime _ qs x (h _)
  have sc (g : GKS (supQ s)) :
      c.χ (π g) = algebraMap (ZMod p) R (((P.roots.χ P.model.action).comp π) g) := by
    rw [eq,scal]
  have S : Constants.Short G (form (ZMod p)) ((P.roots.χ P.model.action).comp π) :=
    eq.symm ▸ short
  have dual := duality e M hp odd G eq (red.sim sc) (Prime.dual p)
    (dual_apply p) (columns_dim p) none dims
  let j₀ := Read.inc (ZMod p) R (I := Two)
  have back (x : Leaf p) : red.p (j₀ x) = x :=
    funext fun l => (pr _ l).trans (red.ρ.commutes (x l))
  let charts := Constants.jet_family G j₀ P.lc (P.direction e R) good red
    (mapVector (algebraMap (ZMod p) R)).map_smulₛₗ (Read.frame_pair p) sc
    (Read.frame_nd p) back nil S
  let lift := Constants.local_lift e L₀ M j G act j₀ hc fixed P.onto P.lc (P.direction e R)
    good Y proj old retained
  exact P.endpoint_basis e hp odd E red atPrime quiet scal fix Y units lost G lift charts dual
    basis (Read.frame_nd p)

end Packet
end FieldModel
end ECPoints.Global.Prime.Excision.Marked
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Packet.endpoint_frame
