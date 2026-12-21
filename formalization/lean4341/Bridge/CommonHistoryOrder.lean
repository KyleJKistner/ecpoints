import Bridge.PrimeFixedFrame
import Bridge.PrimeExcisionJet

/-!
# Generalization of PrimeFixedSupport to arbitrary switch order N.

 Reading the retained arithmetic support

A signed switch with one infinitesimal coordinate preserves the small
jet conditions. The reduction comes from the same normalized integral
model on the larger support.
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

variable (p : Nat.Primes) {s t : Set Nat.Primes} (i : s ⊆ t)
  (M : Marks s) (L : Marks t)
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

local notation "W" => restrict point M L i G act
local notation "m₀" => MonoidHom.comp (Jet.L c dir) π
local notation "k" => ZMod p
local notation "j₀" => inc (ZMod p) R

omit [StarRing (ZMod p)] [TrivialStar (ZMod p)] in
theorem fixed (onto : Surjective (red (I := Two) (ι := ι) (p := N) ρ))
    (res : ∀ g x, red ρ (universal a ν g x) = κ g (red ρ x))
    (equiv : ∀ g x, vec ρ u sq ch (universal a ν g x) =
      Jet.L c dir (π (project i g)) (vec ρ u sq ch x))
    (active : ∀ v, (∀ g, ν ((sites point L).loc v g) = 1) ∨ G.pos v = Positive.silent _ _) :
    Constants.Fixed (W) (sectionJet (ZMod p) R) (m₀) :=
  Constants.fixed_small point M L i G act (sectionJet (ZMod p) R)
    (β := ((Jet.L c dir).comp π).comp (project i)) rfl
    (fixed_large ρ u sq ch G onto res equiv active)

variable (fix : Constants.Fixed (restrict point M L i G act) (sectionJet (ZMod p) R)
    ((Jet.L c dir).comp π))
  (Q : FixedDiagram (sites point L) (𝓝) (fun _ => 𝓝) a ν)
  [StarRing A] {I : Ideal (GroupRing A (Switches ι N))}
  {f : Translation.Form (GroupRing A (Switches ι N)) (Two → GroupRing A (Switches ι N))}
  {ω : GKS (supQ t) →* GroupRing A (Switches ι N)} {ξ' : GKS (supQ t) →* ZMod p}
  (source : Chart.Family (red ρ) I f ω (form (ZMod p)) ξ' Q.source G)

local notation "K" => Constants.jet_diagram (W) (j₀) lc dir fix

omit [TrivialStar (ZMod p)] in
include source in
theorem terms (v : s) :
    (∀ x ∈ (Q.source.pos (old i v)).u1, (fun g => vec ρ u sq ch (x g)) ∈ ((K).pos v).u1) ∧
    (∀ z ∈ (Q.source.pos (old i v)).u2, (fun g h => vec ρ u sq ch (z g h)) ∈ ((K).pos v).u2) := by
  constructor
  · intro x hx
    change _ ∈ ConstantPositive.extend R[ε] ((sectionJet (ZMod p) R).compLeft _)
      (((W).pos v).u1)
    rw [restrict_first]
    exact first ρ u sq ch Q G source (old i v) x hx
  · intro z hz
    change _ ∈ ConstantPositive.extend R[ε] (((sectionJet (ZMod p) R).compLeft _).compLeft _)
      (((W).pos v).u2)
    rw [restrict_second]
    exact second ρ u sq ch Q G source (old i v) z hz

variable [Finite R] {ξ : GKS (supQ s) →* ZMod p}
  (jred : JetReduction c π (form (ZMod p)) μ)
  (pr : ∀ x l, jred.p x l = jred.ρ (x l))
  (scal : ∀ g, c.χ (π g) = algebraMap (ZMod p) R (ξ g))
  {n : ℕ} (nil : RingHom.ker jred.ρ.toRingHom ^ n = ⊥)

def charts (eq : ξ' = ξ.comp (project i))
    (hz : ∀ v, (G.pos v).u2 = ⊥ ∧ (G.pos v).u3 = ⊥) :
    Chart.Family jred.jet (JetRing.m jred.ρ.toRingHom) (Jet.form (form R))
      ((Jet.chi c).comp π) (form (ZMod p)) ξ (K) (W) := by
  have res := Constants.of_family point L G source (fun v => (hz v).1) (fun v => (hz v).2)
  have old := Constants.restrict_short point M L i G act eq res
  refine Constants.jet_family (W) (j₀) lc dir fix jred (mapVector (algebraMap k R)).map_smulₛₗ
    (frame_pair p) scal (frame_nd p) ?_ nil old
  intro x
  exact funext fun l => (pr _ l).trans (jred.ρ.commutes (x l))

end ECPoints.Global.Prime.Excision.Read.Arbitrary

#print axioms ECPoints.Global.Prime.Excision.Read.Arbitrary.fixed
#print axioms ECPoints.Global.Prime.Excision.Read.Arbitrary.terms
#print axioms ECPoints.Global.Prime.Excision.Read.Arbitrary.charts
