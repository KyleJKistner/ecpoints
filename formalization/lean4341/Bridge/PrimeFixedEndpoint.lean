import Bridge.PrimeFixedSupport

/-!
# A marked signed reading of one arithmetic realization

The realization on the full support is fixed before selecting the
smaller support and the direction. Only the old marked identity and
its representatives are supplied. All mixed trace, jet chart and
local submodule comparisons use the actual fixed diagram.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision.Read
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

attribute [local instance] Site.grp Site.top Site.cont Site.sep
open Selmer.ContinuousFibre
open ECPoints.Curve ECPoints.Global.NorthBridge Selmer.ResidualRows
open Selmer.Frobenius DualNumber TrivSqZeroExt
open scoped Selmer.Pairing ECPoints.Tate

open Selmer.ProjectiveTables ScalarRealization.Compact
attribute [local instance] JetRing.finite TraceExtension.dual_finite



open Selmer.SwitchRing Selmer.SwitchRing.Frame Normalize Matrix
attribute [local instance] jet_free jet_finite

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) {s t : Set Nat.Primes}
  [Fintype s] [Fintype t] (i : s ⊆ t)
  (M : Marks s) (L : Marks t) (hp : p ∈ s) (odd : 2 < p.val)
  (quiet : ∀ q ∈ t, q ∉ s → Quiet E p q)
  {A R ι d Γ : Type*} [Group Γ] [CommRing A] [Fintype ι] [DecidableEq ι]
  [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  (ρ : A →+* ZMod p) (u : ι → R[ε]) (sq : ∀ j, u j ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
  {a : GKS (supQ t) →* Matrix Two Two A}
  {ν : GKS (supQ t) →* Switches ι p.val}
  {κ : GKS (supQ t) →* Module.End (ZMod p) (Leaf p)}
  {μ : GKS (supQ s) →* Module.End (ZMod p) (Leaf p)}
  {G : Diagram (sites point L) κ (𝓝) (fun _ => 𝓝)}
  (act : κ = μ.comp (project i))
  {π : GKS (supQ s) →* Γ} (lc : LC₁ (𝓝) π)
  {c : Cochain (form R) Γ d} (dir : Direction Γ R)

  [Finite R] [FiniteDimensional (ZMod p) R] [Fintype d] [DecidableEq d]
  [StarRing A] [Finite (GroupRing A (Switches ι p.val))]
  (Q : FixedDiagram (sites point L) (𝓝) (fun _ => 𝓝) a ν)
  {f : Translation.Form (GroupRing A (Switches ι p.val)) (Two → GroupRing A (Switches ι p.val))}
  {ω : GKS (supQ t) →* GroupRing A (Switches ι p.val)} {ξ' : GKS (supQ t) →* ZMod p}
  {tr : Chart.Transition (red ρ) f ω (form (ZMod p)) ξ' (universal a ν) κ}
  {source : Chart.Family (red ρ) (RingHom.ker tr.ρ) f ω (form (ZMod p)) ξ' Q.source G}
  (v : t) (n : ℕ) {hn : 0 < p.val ^ (n+1)}
  {φ : ZMod (p.val ^ (n+1)) →+* GroupRing A (Switches ι p.val)}
  (D : (Prime.normalized (i hp) point L odd v n).Input hn φ tr source)
  {b : Basis d (ZMod p) (GlobalSelmer G)} {Δ : Matrix d d (GroupRing A (Switches ι p.val))}
  (src : D.model.Realizes b Δ)
  {ξ : GKS (supQ s) →* ZMod p}
  (jred : JetReduction c π (form (ZMod p)) μ)
  (pr : ∀ x l, jred.p x l = jred.ρ (x l))
  (scal : ∀ g, c.χ (π g) = algebraMap (ZMod p) R (ξ g))
  (atPrime : ∀ q : Nat.Primes, κ.comp (loc point t q) = localRep E p q)
  (silent : ∀ v : t, v.val ∉ s → Q.base.pos v = Positive.silent _ _)
  (onNew : ∀ v : t, v.val ∉ s → G.pos v = Positive.silent _ _)
  (hz : ∀ v, (G.pos v).u2 = ⊥ ∧ (G.pos v).u3 = ⊥)
  (equiv : ∀ g x, vec ρ u sq ch (universal a ν g x) =
      Jet.L c dir (π (project i g)) (vec ρ u sq ch x))

local notation "W" => restrict point M L i G act
local notation "m₀" => MonoidHom.comp (Jet.L c dir) π
local notation "k" => ZMod p
local notation "j₀" => inc (ZMod p) R

variable (fix : Constants.Fixed (restrict point M L i G act) (sectionJet (ZMod p) R)
    ((Jet.L c dir).comp π))

local notation "K" => Constants.jet_diagram (W) (j₀) lc dir fix

include quiet src pr scal atPrime silent onNew hz equiv in
theorem endpoint (eq : ξ = Prime.character hp)
    {x : d → GKS (supQ s) → Jet.V R (Two → R)} {Z : Matrix d d R}
    (marked : letI := JetRing.maximal_alg jred.ρ
      ActionSwitch.Endpoint (K) (Jet.form (form R)) (shift point M (normalized point M hp odd) eq)
        (JetRing.m jred.ρ.toRingHom) x Z)
    (reps : ∀ j, ∃ z : selmerCycles G, z.val = jred.jet ∘ (x j ∘ project i) ∧ classOfGlobal G z = b j)
    {l : ℕ} (nil : RingHom.ker jred.ρ.toRingHom ^ (l+1) = ⊥)
    (high : ∀ j h, Z j h ∈ RingHom.ker jred.ρ.toRingHom ^ l) :
    Δ.map (scalarMap ρ u sq ch) = Pairing.deform 0 Z := by
  have et : ξ' = ξ.comp (project i) := (actual_character point L (i hp) odd v n D).trans
    ((project_char i hp).symm.trans (congrArg (fun w => MonoidHom.comp w (project i)) eq.symm))
  let T := charts p i M L ρ act lc dir fix Q source jred pr scal nil et hz
  have h := terms p i M L ρ u sq ch act lc dir fix Q source
  have sqv (z : Two → GroupRing A (Switches ι p.val)) :
      jred.jet (vec ρ u sq ch z) = red ρ z :=
    funext fun j => (pr _ j).trans (congrFun (residue_compat ρ u sq ch jred.ρ z) j)
  exact jet_endpoint E p i M L hp odd quiet jred dir v n D src atPrime act scal (frame_nd p)
    T (smul ρ u sq ch) equiv (fun w => (h w).1) (fun w => (h w).2) sqv
    (fun w hw => silent_source Q w (silent w hw)) onNew eq marked reps nil high

end ECPoints.Global.Prime.Excision.Read

#print axioms ECPoints.Global.Prime.Excision.Read.endpoint
