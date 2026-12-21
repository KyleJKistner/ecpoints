import Bridge.PrimeFixedLift
import Bridge.PrimeExcisionJet
import Bridge.PrimeExcisionDual

/-!
# Residual duality on every retained support

The normalized realization on the full support already forces every
old fixed vector to be zero and every retained positive condition to
be half-dimensional. Invoke rational global duality on the smaller
support, including the case where its normalizing sites have changed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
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



variable (e : Embeddings) {s t : Set Nat.Primes} (M : Marks s) (L : Marks t)
  (i : s ⊆ t) {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
  {μ : GKS (supQ s) →* Module.End k W}
  {ν : GKS (supQ t) →* Module.End k W}
  (G : Diagram (sites e L) ν (𝓝) (fun _ => 𝓝))
  (act : ν = μ.comp (project i))

private theorem local_dims {Δ Γ Λ : Type*} [Group Δ] [Group Γ] [Group Λ]
    {α : Γ →* Module.End k W} {N : Δ → Filter Δ}
    {l : Δ →* Γ} {r : Δ →* Λ} {π : Λ →* Γ} (h : π.comp r = l)
    (P : Positive ((α.comp π).comp r) N)
    (dims : finrank k (PlaceH1 ((α.comp π).comp r) N) ≤
      2 * finrank k (placeImage ((α.comp π).comp r) N P.u1)) :
    finrank k (PlaceH1 (α.comp l) N) ≤
      2 * finrank k (placeImage (α.comp l) N (unpull h P).u1) := by
  subst l
  exact dims

theorem restrict_dims
    (dims : ∀ v, finrank k (HAt (sites e L) ν (fun _ => 𝓝) v) ≤ 2 * finrank k (positiveAt G v))
    (v : s) : finrank k (HAt (sites e M) μ (fun _ => 𝓝) v) ≤
      2 * finrank k (positiveAt (restrict e M L i G act) v) := by
  subst ν
  exact local_dims (α := μ) (project_loc e i v.val) (G.pos (old i v)) (dims (old i v))

open Selmer.SwitchRing.Frame
variable {p : Nat.Primes} [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {α : GKS (supQ s) →* Module.End (ZMod p) (Leaf p)}
  {β : GKS (supQ t) →* Module.End (ZMod p) (Leaf p)}
  (J : Diagram (sites e L) β (𝓝) (fun _ => 𝓝))
  (eq : β = α.comp (project i)) [Fintype s]
  (hp : p ∈ s) (odd : 2 < p.val)
  {χ : GKS (supQ s) →* ZMod p}
  (cyclo : χ = character hp)
  (sim : ∀ g x y, (form (ZMod p)).pair (α g x) (α g y) = χ g * (form (ZMod p)).pair x y)

include sim in
theorem restricted_duality
    (fixed : ∀ w, (∀ g, β g w = w) → w = 0)
    (dims : ∀ v, finrank (ZMod p) (HAt (sites e L) β (fun _ => 𝓝) v) ≤
      2 * finrank (ZMod p) (positiveAt J v)) :
    Duality e M (restrict e M L i J eq) (form (ZMod p))
      (shift e M (normalized e M hp odd) cyclo) := by
  subst β
  exact duality e M hp odd _ cyclo sim (dual p) (dual_apply p) (columns_dim p)
    (fun x hx => fixed x fun g => hx (project i g)) (restrict_dims e M L i J rfl dims)

end ECPoints.Global.Prime.Excision.Constants

#print axioms ECPoints.Global.Prime.Excision.Constants.restrict_dims
#print axioms ECPoints.Global.Prime.Excision.Constants.restricted_duality
