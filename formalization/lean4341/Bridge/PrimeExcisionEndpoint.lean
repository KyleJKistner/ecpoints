import Bridge.NorthExcision
import Bridge.PrimeExcisionTarget
import Selmer.MixedExcisionTarget

/-!
# From one arithmetic model to a marked mixed coefficient

Here the old and new sites are rational primes, the residual action
is the geometric action on the first kernel and the scalar trace is
normalized at a single coherent family. All excision data and both
normalizations are constructed internally. The local terms of the
large jet need only retain the two indicated old positive terms.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 150000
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

open Selmer.ProjectiveTables ScalarRealization.Compact
attribute [local instance] JetRing.finite TraceExtension.dual_finite

section Span
variable (p : Nat.Primes)
  {s t : Set Nat.Primes} [Fintype s] [Fintype t] (i : s ⊆ t)
  (M : Marks s) (L : Marks t) (hp : p ∈ s) (odd : 2 < p.val)
  {B R V X ι : Type*} [CommRing B] [StarRing B] [Finite B]
  [CommRing R] [StarRing R] [Algebra (ZMod p) R] [Finite R] [FiniteDimensional (ZMod p) R]
  [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  [AddCommGroup V] [Module R[ε] V] [Module.Free R[ε] V] [Module.Finite R[ε] V]
  [AddCommGroup X] [Module B X] [Fintype ι] [DecidableEq ι]
  {μ : GKS (supQ s) →* Module.End R[ε] V}
  {ν : GKS (supQ t) →* Module.End (ZMod p) (Leaf p)}
  {κ : GKS (supQ t) →* Module.End B X}
  {K : Diagram (sites point M) μ (𝓝) (fun _ => 𝓝)}
  (uu : Data (sites point M) (character hp) (𝓝) (fun _ => 𝓝))
  (ww : Data (sites point L) ((character hp).comp (project i)) (𝓝) (fun _ => 𝓝))
  {F : Diagram (sites point L) (μ.comp (project i)) (𝓝) (fun _ => 𝓝)}
  {G : Diagram (sites point L) ν (𝓝) (fun _ => 𝓝)}
  {H : Diagram (sites point L) κ (𝓝) (fun _ => 𝓝)}
  {f : Translation.Form R[ε] V} {f₀ : Translation.Form (ZMod p) (Leaf p)}
  {fs : Translation.Form B X}
  {χ : GKS (supQ t) →* R[ε]} {ω : GKS (supQ t) →* B}
  {pr : V →+ Leaf p} {q : X →+ Leaf p}
  {ρ : Chart.Transition q fs ω f₀ ((character hp).comp (project i)) κ ν}
  {source : Chart.Family q (RingHom.ker ρ.ρ) fs ω f₀ ((character hp).comp (project i)) H G}
  (D : MixedModel.Data ρ source)
  (red : Chart.Transition pr f χ f₀ ((character hp).comp (project i)) (μ.comp (project i)) ν)
  (charts : Chart.Family pr (RingHom.ker red.ρ) f χ f₀ ((character hp).comp (project i)) F G)
  (D' : MixedModel.Data red charts)
  {b : Basis ι (ZMod p) (GlobalSelmer G)} {A : Matrix ι ι B}
  {θ : B →+* R[ε]} {a : X →+ V}
  (src : D.Realizes b A) (change : FibreMorphism.Data H F θ a)
  (sq : ∀ x, pr (a x) = q x)

include odd src change sq in
/-- The same arithmetic span works for any aligned pair of traces. -/
theorem aligned_endpoint
    (J : (retain M t).Added (intermediate point M K t) K)
    (P : (arrow point M L i).Fits (intermediate point M K t) F)
    (agree : Agree point M L i hp uu ww)
    (norm : D.Normalized ww)
    (norm' : D'.Normalized ww)
    (scalarMap : ∀ a, red.ρ (θ a) = ρ.ρ a)
    {m : Ideal R[ε]} [m.IsMaximal] {x : ι → GKS (supQ s) → V} {Z : Matrix ι ι R}
    (marked : ActionSwitch.Endpoint K f uu m x Z)
    (reps : ∀ j, ∃ z : selmerCycles G, z.val = pr ∘ (x j ∘ project i) ∧ classOfGlobal G z = b j)
    (ann : ∀ r ∈ m, ∀ j l, r.fst * Z j l = 0) :
    A.map θ = Pairing.deform 0 Z := by
  exact src.switch_endpoint (e := retain M t) (r := arrow point M L i)
    (B := middle point M t) (L' := μ) (H := intermediate point M K t) (K := K)
    (N' := 𝓝) (O' := O point s t) (ξ := character hp)
    (D' := D') (F := F) (p := pr) (f := f) (L := μ.comp (project i)) (red := red)
    (charts := charts) (m := m) (x := x) (Z := Z)
    change scalarMap sq J P uu ww (scalar point M hp) (old i)
    (extra point M L i) (matchOld point M L i hp uu ww agree)
    (vanishing hp odd) (vanishing_large i hp odd) (split_residue _)
    norm' norm marked reps ann

end Span

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {s t : Set Nat.Primes} [Fintype s] [Fintype t] (i : s ⊆ t)
  (M : Marks s) (L : Marks t) (hp : p ∈ s) (odd : 2 < p.val)
  (quiet : ∀ q ∈ t, q ∉ s → Quiet E p q)
  {B R V X ι : Type*} [CommRing B] [StarRing B] [Finite B]
  [CommRing R] [StarRing R] [Algebra (ZMod p) R] [Finite R] [FiniteDimensional (ZMod p) R]
  [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  [AddCommGroup V] [Module R[ε] V] [Finite V] [Module.Free R[ε] V] [Module.Finite R[ε] V]
  [AddCommGroup X] [Module B X] [Fintype ι] [DecidableEq ι]
  {μ : GKS (supQ s) →* Module.End R[ε] V}
  {ν : GKS (supQ t) →* Module.End (ZMod p) (Leaf p)}
  {κ : GKS (supQ t) →* Module.End B X}
  {K : Diagram (sites point M) μ (𝓝) (fun _ => 𝓝)}
  {F : Diagram (sites point L) (μ.comp (project i)) (𝓝) (fun _ => 𝓝)}
  {G : Diagram (sites point L) ν (𝓝) (fun _ => 𝓝)}
  {H : Diagram (sites point L) κ (𝓝) (fun _ => 𝓝)}
  {f : Translation.Form R[ε] V} {f₀ : Translation.Form (ZMod p) (Leaf p)}
  {fs : Translation.Form B X}
  {ξ : GKS (supQ s) →* ZMod p}
  {χ : GKS (supQ t) →* R[ε]} {ω : GKS (supQ t) →* B}
  {pr : V →+ Leaf p} {q : X →+ Leaf p}
  {ρ : Chart.Transition q fs ω f₀ (ξ.comp (project i)) κ ν}
  {source : Chart.Family q (RingHom.ker ρ.ρ) fs ω f₀ (ξ.comp (project i)) H G}
  (v : t) (n : ℕ) {hn : 0 < p.val ^ (n+1)} {φ : ZMod (p.val ^ (n+1)) →+* B}
  (D : (Prime.normalized (i hp) point L odd v n).Input hn φ ρ source)
  (red : Chart.Transition pr f χ f₀ (ξ.comp (project i)) (μ.comp (project i)) ν)
  (charts : Chart.Family pr (RingHom.ker red.ρ) f χ f₀ (ξ.comp (project i)) F G)
  {b : Basis ι (ZMod p) (GlobalSelmer G)} {A : Matrix ι ι B}
  {θ : B →+* R[ε]} {a : X →+ V}
  (src : D.model.Realizes b A) (change : FibreMorphism.Data H F θ a)
  (sq : ∀ x, pr (a x) = q x)
  (atPrime : ∀ q : Nat.Primes, ν.comp (loc point t q) = localRep E p q)
  (kept : Retains point M L i K F)

omit [Fintype s] [Finite B] [TrivialStar (ZMod p)] in
include D in
theorem underlying_character : ξ = character hp := by
  have eq := (actual_character point L (i hp) odd v n D).trans (project_char i hp).symm
  apply MonoidHom.ext
  intro g
  obtain ⟨h,rfl⟩ := (projection_quotient (includePlaces i)).surjective g
  exact DFunLike.congr_fun eq h

include quiet charts src change sq atPrime kept in
/-- Produce the matrix identity over the larger support from the endpoint
over the smaller support. No target model or duality inputs occur here. -/
theorem endpoint
    (eq : ξ = character hp) (ch : χ = twist R[ε] (ξ.comp (project i)))
    {d : ℕ} (nil : RingHom.ker red.ρ ^ d = ⊥)
    (ker : ∀ u, pr u = 0 → u ∈ RingHom.ker red.ρ • (⊤ : Submodule R[ε] V))
    {m : Ideal R[ε]} [m.IsMaximal] {x : ι → GKS (supQ s) → V} {Z : Matrix ι ι R}
    (marked : ActionSwitch.Endpoint K f (shift point M (normalized point M hp odd) eq) m x Z)
    (reps : ∀ j, ∃ z : selmerCycles G, z.val = pr ∘ (x j ∘ project i) ∧ classOfGlobal G z = b j)
    (ann : ∀ r ∈ m, ∀ j l, r.fst * Z j l = 0) :
    A.map θ = Pairing.deform 0 Z := by
  subst ξ
  have sim : ∀ g u w, f.pair (μ (project i g) u) (μ (project i g) w) = χ g * f.pair u w := by
    obtain ⟨_,_,η,_,_,sim,he,_⟩ := marked
    intro g u w
    rw [sim,he,ch]
    rfl
  have dst := target D red charts ch nil ker sim
  let U := normalized point M hp odd
  let W := enlarged point L i hp odd
  have norm := source_normalized point L (i hp) odd v n D (project_char i hp)
  have norm' := (D.switch_integral W dst norm).2
  let J := added_model E p i quiet M L dst.model atPrime K
  have P := fits point M L i K F (fun _ => rfl) kept
  have scalarMap := unique_residue ρ.ρ D.nil.choose_spec (red.ρ.comp θ)
  exact aligned_endpoint p i M L hp odd U W D.model red charts dst.model src change sq J P
    (aligned point M L i hp odd) norm norm' scalarMap marked reps ann

end ECPoints.Global.Prime.Excision

#print axioms ECPoints.Global.Prime.Excision.underlying_character
#print axioms ECPoints.Global.Prime.Excision.aligned_endpoint
#print axioms ECPoints.Global.Prime.Excision.endpoint
