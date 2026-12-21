import Bridge.PrimeFixedRestrict
import Bridge.PrimeOldOrigin

/-!
# The local lift in the old marked calculation

Every site other than an old switch or the two marked primes is
retained. Its positive term is the old span of constants. The local
map is the identity after matching that prime in the smaller support.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision.Constants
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

open ActionSwitch Sources
variable (e : Embeddings) {s t : Set Nat.Primes} (M : Marks s) (L : Marks t)
  (i : s ⊆ t)
  {p : Nat.Primes} {R V W ι : Type} [CommRing R] [StarRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module (ZMod p) W]
  {μ : GKS (supQ s) →* Module.End (ZMod p) W}
  {ν : GKS (supQ t) →* Module.End (ZMod p) W}
  (G : Diagram (sites e L) ν (𝓝) (fun _ => 𝓝)) (act : ν = μ.comp (project i))
  {β : GKS (supQ s) →* Module.End R V}
  (j : W →+ V) (hc : LC₁ (𝓝) β)
  (fix : Fixed (restrict e M L i G act) j β)
  {Γ : Type} [Group Γ] {π : GKS (supQ t) →* Γ}
  (onto : Surjective π) (lc : LC₁ (𝓝) π)
  {f : Translation.Form R V} {c : Cochain f Γ ι} {χ : GKS (supQ s) →* R}
  (dir : Direction Γ R)
  (good : Fixed G ((Jet.incl R).comp j) ((Jet.L c dir).comp π))

local notation "XX" => sources p e L π onto lc
local notation "K" => jet_diagram G j lc dir good
local notation "P" => restrict e M L i G act
local notation "C" => diagram (P) j hc fix

theorem keep (v : s) (x : GQp v.val → V) (hx : x ∈ ((C).pos v).u1) :
    (fun g => Jet.incl R (x g)) ∈ ((K).pos (old i v)).u1 := by
  change x ∈ ConstantPositive.extend R (j.compLeft (GQp v.val)) (((P).pos v).u1) at hx
  rw [restrict_first] at hx
  exact keeps j _ x hx

variable (Y : Origin (sources p e L π onto lc) c
    (diagram (restrict e M L i G act) j hc fix) χ)
  (proj : Y.π = project i) (prior : Finset t)
  (retained : ∀ v ∉ prior, v ≠ L.q₀ → v ≠ L.q₁ → v.val ∈ s)

def local_lift : Y.LocalLift (K) prior := by
  let index (v : t) : s := if h : v.val ∈ s then ⟨v.val,h⟩ else M.q₀
  have lift (v : t) (h : v ∉ prior) (h₀ : v ≠ L.q₀) (h₁ : v ≠ L.q₁) :
      ∃ ℓ : GQp v.val →* GQp (index v).val,
        (∀ g, Y.π (loc e t v.val g) = loc e s (index v).val (ℓ g)) ∧
        (∀ a ∈ ((C).pos (index v)).u1, (fun g => Jet.incl R (a (ℓ g))) ∈ ((K).pos v).u1) := by
    have hv := retained v h h₀ h₁
    have he : index v = ⟨v.val,hv⟩ := dite_eq_left hv
    rw [he,proj]
    exact ⟨MonoidHom.id _,fun _ => rfl,fun x hx =>
      keep e M L i G act j hc fix lc dir good ⟨v.val,hv⟩ x hx⟩
  exact {
    j := index
    map v h h₀ h₁ := (lift v h h₀ h₁).choose
    square v h h₀ h₁ := (lift v h h₀ h₁).choose_spec.1
    keep v h h₀ h₁ := (lift v h h₀ h₁).choose_spec.2 }

end ECPoints.Global.Prime.Excision.Constants

#print axioms ECPoints.Global.Prime.Excision.Constants.local_lift
