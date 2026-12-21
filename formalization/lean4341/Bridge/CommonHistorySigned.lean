import Bridge.CommonHistoryJoined

/-!
# Generalization of PrimeJoinedSigned to arbitrary switch order N.

 The signed comparison before the final order test

This variant of PrimeFixedSigned retains the full comparison path.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision.Read.Arbitrary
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
  {N : ℕ} [NeZero N]
  {A R ι d Γ : Type*} [Group Γ] [CommRing A] [Fintype ι] [DecidableEq ι]
  [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  (ρ : A →+* ZMod p) (u : ι → R[ε]) (sq : ∀ j, u j ^ 2 = 0) (ch : (N : R[ε]) = 0)
  {a : GKS (supQ t) →* Matrix Two Two A}
  {ν : GKS (supQ t) →* Switches ι N}
  {κ : GKS (supQ t) →* Module.End (ZMod p) (Leaf p)}
  {μ : GKS (supQ s) →* Module.End (ZMod p) (Leaf p)}
  {G : Diagram (sites point L) κ (𝓝) (fun _ => 𝓝)}
  (act : κ = μ.comp (project i))
  {π : GKS (supQ s) →* Γ} (lc : LC₁ (𝓝) π)
  {c : Cochain (form R) Γ d} (dir : Direction Γ R)

  [Finite R] [FiniteDimensional (ZMod p) R] [Fintype d] [DecidableEq d]
  [StarRing A] [Finite (GroupRing A (Switches ι N))]
  (Q : FixedDiagram (sites point L) (𝓝) (fun _ => 𝓝) a ν)
  {f : Translation.Form (GroupRing A (Switches ι N)) (Two → GroupRing A (Switches ι N))}
  {ω : GKS (supQ t) →* GroupRing A (Switches ι N)} {ξ' : GKS (supQ t) →* ZMod p}
  {tr : Chart.Transition (red ρ) f ω (form (ZMod p)) ξ' (universal a ν) κ}
  {source : Chart.Family (red ρ) (RingHom.ker tr.ρ) f ω (form (ZMod p)) ξ' Q.source G}
  (v : t) (n : ℕ) {hn : 0 < p.val ^ (n+1)}
  {φ : ZMod (p.val ^ (n+1)) →+* GroupRing A (Switches ι N)}
  (D : (Prime.normalized (i hp) point L odd v n).Input hn φ tr source)
  {b : Basis d (ZMod p) (GlobalSelmer G)} {Δ : Matrix d d (GroupRing A (Switches ι N))}
  (src : D.model.Realizes b Δ)
  {ξ : GKS (supQ s) →* ZMod p}
  (jred : JetReduction c π (form (ZMod p)) μ)
  (pr : ∀ x l, jred.p x l = jred.ρ (x l))
  (scal : ∀ g, c.χ (π g) = algebraMap (ZMod p) R (ξ g))
  (atPrime : ∀ q : Nat.Primes, κ.comp (loc point t q) = localRep E p q)
  (silent : ∀ v : t, v.val ∉ s → Q.base.pos v = Positive.silent _ _)
  (onNew : ∀ v : t, v.val ∉ s → G.pos v = Positive.silent _ _)
  (hz : ∀ v, (G.pos v).u2 = ⊥ ∧ (G.pos v).u3 = ⊥)

  (active : ∀ v, (∀ g, ν ((sites point L).loc v g) = 1) ∨ G.pos v = Positive.silent _ _)
  (j : ι) (eps : u j = ε) (other : ∀ z, z ≠ j → (u z).snd = 0)
  (η : GKS (supQ t) → Fin N) (inverse : ∀ g, (ν g).toAdd j = -η g)
  (slope : ∀ g, dir.ψ (π (project i g)) = ((η g).val : R))
  (base : ∀ g x, c.L (π (project i g)) x =
    («prefix» u sq ch (ν g)).fst • ((a g).map (beta ρ) *ᵥ x))

local notation "W" => restrict point M L i G act
local notation "k" => ZMod p
local notation "j₀" => inc (ZMod p) R

include quiet src pr scal atPrime silent onNew hz active eps other inverse slope base in
theorem signed_joined (eq : ξ = Prime.character hp)
    {x : d → GKS (supQ s) → Jet.V R (Two → R)} {Z : Matrix d d R}
    (marked : letI := JetRing.maximal_alg jred.ρ
      ∀ fix : Constants.Fixed (W) (sectionJet (ZMod p) R) ((Jet.L c dir).comp π),
      ActionSwitch.Endpoint (Constants.jet_diagram (W) (j₀) lc dir fix) (Jet.form (form R))
        (shift point M (normalized point M hp odd) eq) (JetRing.m jred.ρ.toRingHom) x Z)
    (reps : ∀ j, ∃ z : selmerCycles G, z.val = jred.jet ∘ (x j ∘ project i) ∧ classOfGlobal G z = b j)
    {l : ℕ} (nil : RingHom.ker jred.ρ.toRingHom ^ (l+1) = ⊥) :
    Transfer.Joined (JetRing.m jred.ρ.toRingHom)
      (Δ.map (scalarMap ρ u sq ch)) (Pairing.deform 0 Z) := by
  have equiv := Read.action ρ u sq ch a ν c dir (π.comp (project i)) j eps other η inverse slope base
  have fix := Read.Arbitrary.fixed p i M L ρ u sq ch (G := G) act (π := π) (c := c) dir
    tr.onto tr.act equiv active
  exact endpoint_joined E p i M L hp odd quiet ρ u sq ch act lc dir Q v n D src jred pr scal
    atPrime silent onNew hz equiv fix eq (marked fix) reps nil

end ECPoints.Global.Prime.Excision.Read.Arbitrary

#print axioms ECPoints.Global.Prime.Excision.Read.Arbitrary.signed_joined
