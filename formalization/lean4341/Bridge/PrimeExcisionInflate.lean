import Bridge.NorthExcision
import Selmer.FibreMorphism

/-!
# Extending a jet diagram by silent conditions

An enlarged diagram and reduction charts are constructed from the
smaller ones. Only the comparisons on the retained places and the
zero terms of the source at the discarded places enter the map.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 60000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision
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




variable (e : Embeddings) {s t : Set Nat.Primes} (M : Marks s) (L : Marks t)
  (i : s ⊆ t) {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {μ : GKS (supQ s) →* Module.End R V}
  (K : Diagram (sites e M) μ (𝓝) (fun _ => 𝓝))


section Pull
variable {Δ Γ Λ : Type*} [Group Δ] [Group Γ] [Group Λ]
  {α : Γ →* Module.End R V} {N : Δ → Filter Δ}
  {l : Δ →* Γ} {r : Δ →* Λ} {π : Λ →* Γ} (h : π.comp r = l)

def pull (h : π.comp r = l) (P : Positive (α.comp l) N) : Positive ((α.comp π).comp r) N :=
  ((MonoidHom.comp_assoc r π α).trans (congrArg α.comp h)).symm ▸ P

theorem pull_u1 (P : Positive (α.comp l) N) : (pull h P).u1 = P.u1 := by
  subst l
  rfl

theorem pull_u2 (P : Positive (α.comp l) N) : (pull h P).u2 = P.u2 := by
  subst l
  rfl

theorem pull_lc [TopologicalSpace Γ] [TopologicalSpace Λ] (cont : Continuous π)
    (act : LC₁ (𝓝) α) : LC₁ (𝓝) (α.comp π) :=
  fun g => cont.continuousAt (act (π g))

theorem pull_fixed (h : π.comp r = l)
    (h0 : ∀ x, (∀ g, α (l g) x = x) → x = 0) :
    ∀ x, (∀ g, ((α.comp π).comp r) g x = x) → x = 0 := by
  subst l
  exact h0

def pull_chart {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    [StarRing R] [StarRing k] {β : Γ →* Module.End k W}
    {f : Translation.Form R V} {f₀ : Translation.Form k W}
    {χ : Γ →* R} {ξ : Γ →* k} {pr : V →+ W} {I : Ideal R}
    {P : Positive (α.comp l) N} {Q : Positive (β.comp l) N}
    (c : Chart pr I f (χ.comp l) f₀ (ξ.comp l) P Q) :
    Chart pr I f ((χ.comp π).comp r) f₀ ((ξ.comp π).comp r) (pull h P) (pull h Q) := by
  subst l
  exact c

end Pull

def inflatePos (v : t) :
    Positive ((μ.comp (project i)).comp ((sites e L).loc v)) (𝓝) :=
  if hv : v.val ∈ s then
    pull (project_loc e i v.val) (K.pos ⟨v.val,hv⟩)
  else Positive.silent _ _

def inflate : Diagram (sites e L) (μ.comp (project i)) (𝓝) (fun _ => 𝓝) where
  mul := mul_nhds
  local_mul _ := mul_nhds
  loc := site_cont e L
  act := pull_lc (projection_quotient (includePlaces i)).continuous K.act
  pos := inflatePos e M L i K

theorem inflate_old (v : s) : (inflate e M L i K).pos (old i v) =
    pull (project_loc e i v.val) (K.pos v) :=
  dite_eq_left v.property

theorem inflate_new (v : t) (hv : v.val ∉ s) :
    (inflate e M L i K).pos v = Positive.silent _ _ := dite_eq_right hv

theorem inflate_retains : Retains e M L i K (inflate e M L i K) := by
  intro v
  rw [inflate_old,pull_u1,pull_u2]
  exact ⟨le_rfl,le_rfl⟩


section ChartTransfer

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
  [StarRing R] [StarRing k]
  {ν : GKS (supQ s) →* Module.End k W}
  (J : Diagram (sites e M) ν (𝓝) (fun _ => 𝓝))
  (G : Diagram (sites e L) (ν.comp (project i)) (𝓝) (fun _ => 𝓝))
  {f : Translation.Form R V} {f₀ : Translation.Form k W}
  {χ : GKS (supQ s) →* R} {ξ : GKS (supQ s) →* k}
  {pr : V →+ W} {I : Ideal R}
  (c : Chart.Family pr I f χ f₀ ξ K J)
  (onOld : ∀ v : s, G.pos (old i v) = pull (project_loc e i v.val) (J.pos v))
  (onNew : ∀ v : t, v.val ∉ s → G.pos v = Positive.silent _ _)
  (fixed : ∀ v : t, v.val ∉ s → ∀ x, (∀ g, ν (loc e s v.val g) x = x) → x = 0)

def inflate_charts :
    Chart.Family pr I f (χ.comp (project i)) f₀ (ξ.comp (project i)) (inflate e M L i K) G := by
  intro v
  by_cases hv : v.val ∈ s
  · let w : s := ⟨v.val,hv⟩
    suffices ∀ w : s, Chart pr I f ((χ.comp (project i)).comp ((sites e L).loc (old i w)))
        f₀ ((ξ.comp (project i)).comp ((sites e L).loc (old i w)))
        ((inflate e M L i K).pos (old i w)) (G.pos (old i w)) from this w
    intro a
    rw [inflate_old,onOld]
    exact pull_chart (project_loc e i a.val) (c a)
  · rw [inflate_new e M L i K v hv,onNew v hv]
    exact Chart.silent _ _ _ _ _ _ _ _ _ (pull_fixed (project_loc e i v.val) (fixed v hv))

end ChartTransfer

section Transfer
variable {B X : Type*} [CommRing B] [AddCommGroup X] [Module B X]
  {κ : GKS (supQ t) →* Module.End B X}
  (H : Diagram (sites e L) κ (𝓝) (fun _ => 𝓝))
  (θ : B →+* R) (a : X →+ V)
  (sm : ∀ r x, a (r • x) = θ r • a x)
  (eq : ∀ g x, a (κ g x) = μ (project i g) (a x))
  (one : ∀ v : s, ∀ x ∈ (H.pos (old i v)).u1, (fun g => a (x g)) ∈ (K.pos v).u1)
  (two : ∀ v : s, ∀ z ∈ (H.pos (old i v)).u2, (fun g h => a (z g h)) ∈ (K.pos v).u2)
  (silent : ∀ v : t, v.val ∉ s → (H.pos v).u1 = ⊥ ∧ (H.pos v).u2 = ⊥)

include sm eq one two silent in
theorem inflate_change : FibreMorphism.Data H (inflate e M L i K) θ a where
  smul := sm
  act := eq
  reduce₁ := by
    intro v x hx
    by_cases hv : v.val ∈ s
    · let w : s := ⟨v.val,hv⟩
      change (fun g => a (x g)) ∈ ((inflate e M L i K).pos (old i w)).u1
      rw [inflate_old,pull_u1]
      exact one w x hx
    · have ez : x = 0 := (Submodule.mem_bot B).mp ((silent v hv).1 ▸ hx)
      rw [ez]
      simp only [Pi.zero_apply,map_zero]
      exact ((inflate e M L i K).pos v).u1.zero_mem
  reduce₂ := by
    intro v z hz
    by_cases hv : v.val ∈ s
    · let w : s := ⟨v.val,hv⟩
      change (fun g h => a (z g h)) ∈ ((inflate e M L i K).pos (old i w)).u2
      rw [inflate_old,pull_u2]
      exact two w z hz
    · have ez : z = 0 := (Submodule.mem_bot B).mp ((silent v hv).2 ▸ hz)
      rw [ez]
      simp only [Pi.zero_apply,map_zero]
      exact ((inflate e M L i K).pos v).u2.zero_mem

end Transfer
end ECPoints.Global.Prime.Excision

#print axioms ECPoints.Global.Prime.Excision.inflate_change
#print axioms ECPoints.Global.Prime.Excision.inflate_charts
