import Bridge.PrimeFixedJet
import Bridge.PrimeOldDescent

/-!
# Retaining a short residual chart along a change of support

The scalar and residual actions can be given by any equal presentations.
The old places keep their actual submodules of cochains, including the
local comparison and cup exactness.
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

section Pull

variable {Δ Γ Λ : Type*} [Group Δ] [Group Γ] [Group Λ]
  {α : Γ →* Module.End k W} {N : Δ → Filter Δ}
  {l : Δ →* Γ} {r : Δ →* Λ} {π : Λ →* Γ} (h : π.comp r = l)
  (P : Positive ((α.comp π).comp r) N)

theorem unpull_zero : (unpull h P).u0 = P.u0 := by
  subst l
  rfl

theorem unpull_silent : unpull h P = Positive.silent _ _ ↔ P = Positive.silent _ _ := by
  subst l
  rfl

variable [StarRing k] {ξ : Γ →* k} {f₀ : Translation.Form k W}

theorem unpull_short (a : P.Good f₀ ((ξ.comp π).comp r)) (b : LocalComparison P)
    (c : P.u2 = ⊥) (d : P.u3 = ⊥) :
    (unpull h P).Good f₀ (ξ.comp l) ∧ LocalComparison (unpull h P) ∧
    (unpull h P).u2 = ⊥ ∧ (unpull h P).u3 = ⊥ := by
  subst l
  exact ⟨a,b,c,d⟩

end Pull

theorem restrict_zero (v : s) : ((restrict e M L i G act).pos v).u0 =
    (G.pos (old i v)).u0 := by
  subst ν
  exact unpull_zero (project_loc e i v.val) (G.pos (old i v))

theorem restrict_silent (v : s) :
    (restrict e M L i G act).pos v = Positive.silent _ _ ↔
      G.pos (old i v) = Positive.silent _ _ := by
  subst ν
  exact unpull_silent (project_loc e i v.val) (G.pos (old i v))

section Fixed
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {α : GKS (supQ s) →* Module.End R V}
  {β : GKS (supQ t) →* Module.End R V}
  (j : W →+ V)

theorem fixed_big (eq : β = α.comp (project i))
    (small : Fixed (restrict e M L i G act) j α)
    (new : ∀ v : t, v.val ∉ s → G.pos v = Positive.silent _ _) :
    Fixed G j β := by
  subst ν β
  intro v
  by_cases hv : v.val ∈ s
  · rcases small ⟨v.val,hv⟩ with h|h
    · exact Or.inl h
    · exact Or.inr ((restrict_silent e M L i G rfl ⟨v.val,hv⟩).mp h)
  · exact Or.inr (new v hv)

theorem fixed_small (eq : β = α.comp (project i)) (big : Fixed G j β) :
    Fixed (restrict e M L i G act) j α := by
  subst ν β
  intro v
  rcases big (old i v) with h|h
  · exact Or.inl h
  · exact Or.inr ((restrict_silent e M L i G rfl v).mpr h)

end Fixed

variable [StarRing k] {ξ : GKS (supQ s) →* k} {ξ' : GKS (supQ t) →* k}
  {f₀ : Translation.Form k W}

theorem restrict_short (eq : ξ' = ξ.comp (project i)) (res : Short G f₀ ξ') :
    Short (restrict e M L i G act) f₀ ξ := by
  subst ν ξ'
  have at_v (v : s) := unpull_short (project_loc e i v.val) (G.pos (old i v))
    (res.good _) (res.compare _) (res.second _) (res.third _)
  exact ⟨fun v => (at_v v).1,fun v => (at_v v).2.1,fun v => (at_v v).2.2.1,
    fun v => (at_v v).2.2.2⟩

section FromFamily
variable {B X : Type*} [CommRing B] [StarRing B] [AddCommGroup X] [Module B X]
  {κ : GKS (supQ t) →* Module.End B X}
  {H : Diagram (sites e L) κ (𝓝) (fun _ => 𝓝)} {q : X →+ W} {I : Ideal B}
  {fs : Translation.Form B X} {ω : GKS (supQ t) →* B}

theorem of_family (charts : Chart.Family q I fs ω f₀ ξ' H G)
    (second : ∀ v, (G.pos v).u2 = ⊥) (third : ∀ v, (G.pos v).u3 = ⊥) :
    Short G f₀ ξ' :=
  ⟨fun v => (charts v).good₀,fun v => (charts v).compare,second,third⟩

end FromFamily

end ECPoints.Global.Prime.Excision.Constants

#print axioms ECPoints.Global.Prime.Excision.Constants.restrict_short
