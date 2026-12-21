import Bridge.PrimeExcisionTrace
import Bridge.PrimeGenerator
import Bridge.PrimeDiagram

/-!
# Residual duality for marked switches on actual arithmetic sites

The local generator from the coherent integral trace pairs nontrivially
with the compact scalar trace used for the smaller switch. Thus the
ordinary local and compact duality results give the exact cochain tests
required by the marked endpoint, with this same trace.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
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
open Selmer.ResidualRows Selmer.ContinuousTail Selmer.ResidualSplitting
open ArithDual ScalarRealization.Compact
variable (e : Embeddings) {s : Set Nat.Primes} (M : Marks s) {p : Nat.Primes}
  (hp : p ∈ s) (odd : 2 < p.val) [Fintype s]
local notation "k" => ZMod p
local notation "A" => sites e M
local notation "U" => normalized e M hp odd
local notation "ξ" => character hp

theorem normalized_nonzero :
    ∃ z ∈ Z (A) (ξ) (𝓝) (fun _ => 𝓝), (U).base z ≠ 0 := by
  let v := M.q₀
  let b := reducedGenerator hp e M odd v 0
  let w : ∀ i, ScalarRealization.cycles ((ξ).comp ((A).loc i)) (𝓝) := Pi.single v b
  have eq : ((0,fun i => (w i).val) : (A).Top k) = (A).atPlace v b.val := by
    refine Prod.ext rfl ?_
    funext i
    by_cases h : i = v
    · subst i
      simp [w,Sites.atPlace]
    · simp [w,Sites.atPlace,h]
  refine ⟨_,local_closed w,?_⟩
  rw [eq,Data.base_value,normalized_inv]
  exact (generator_one hp e M odd v 0).trans_ne one_ne_zero

variable [StarRing (ZMod p)] [TrivialStar (ZMod p)] {W : Type}
  [AddCommGroup W] [Module (ZMod p) W] [Finite W]
  {μ : GKS (supQ s) →* Module.End (ZMod p) W}
  (G : Diagram (sites e M) μ (𝓝) (fun _ => 𝓝))
  {f : Translation.Form (ZMod p) W}

structure Duality (G : Diagram (sites e M) μ (𝓝) (fun _ => 𝓝))
    (f : Translation.Form k W) {χ : GKS (supQ s) →* k}
    (u : Data (A) χ (𝓝) (fun _ => 𝓝)) : Prop where
  finite : ∀ v, FiniteDimensional k (HAt (A) μ (fun _ => 𝓝) v)
  dims : ∀ v, finrank k (HAt (A) μ (fun _ => 𝓝) v) ≤ 2 * finrank k (positiveAt G v)
  dual : ∀ v, PlaceDual (L := μ) f u v
  pt : CompactDuality (A) μ (𝓝) (fun _ => 𝓝) f u.base
  globalDual : GlobalDuality (A) μ (𝓝) (fun _ => 𝓝) f u.base
  topDual : TopDuality G
  cd : ∀ T : ContinuousTail.Extension G, T.FieldCD

theorem duality_of_cohomology
    (sim : ∀ g x y, f.pair (μ g x) (μ g y) = (ξ) g * f.pair x y)
    (D : Cohomology G sim (globalConditions hp) (localConditions e hp) (invariant e hp odd)) :
    Duality e M G f (U) := by
  obtain ⟨y,hy,ny⟩ := normalized_nonzero e M hp odd
  have detect (z : (A).Top k) := scalar_kernel (z := z) (globalConditions hp) (localConditions e hp) G.loc
    (invariant e hp odd) D.reciprocal (vanishing hp odd) D.exactness
  obtain ⟨pt,glob⟩ := duality_of_bijective G sim detect
    (U).base_descends hy ny D.pt
  exact {
    finite := D.finite
    dims := D.dims
    dual := placeDual (globalConditions hp) sim G (localConditions e hp) (invariant e hp odd)
      D.reciprocal D.invariant D.tate
    pt := pt
    globalDual := glob
    topDual := top_of_restriction G (D.glcd W μ G.mul G.act 0) D.restriction
    cd := fun T => field_CD T D.glcd D.loccd }

theorem duality {χ : GKS (supQ s) →* k} (eq : χ = (ξ))
    (sim : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)
    (P : W ≃ₗ[k] Module.Dual k W) (pair : ∀ x y, P x y = f.pair x y)
    (dim : finrank k W = 2) (silent : ∀ x, (∀ g, μ g x = x) → x = 0)
    (dims : ∀ v, finrank k (HAt (A) μ (fun _ => 𝓝) v) ≤
      2 * finrank k (positiveAt G v)) :
    Duality e M G f (shift e M (U) eq) := by
  subst χ
  exact duality_of_cohomology e M hp odd G sim
    (cohomology e hp M G sim P pair odd dim silent dims)

open Selmer.SwitchRing.Frame

theorem column_duality
    {ν : GKS (supQ s) →* Module.End k (Two → k)}
    (H : Diagram (A) ν (𝓝) (fun _ => 𝓝))
    {χ : GKS (supQ s) →* k} (eq : χ = (ξ))
    (sim : ∀ g x y, (form k).pair (ν g x) (ν g y) = χ g * (form k).pair x y)
    {l : s → ℕ}
    (rank : ∀ v, finrank k (LinearMap.ker (FibreSubgroup.principal (ν.comp ((A).loc v)))) +
      l v ≤ finrank k (positiveAt H v))
    (extra : 0 < l ⟨p,hp⟩)
    (compare : ∀ v, LocalComparison (H.pos v))
    (v₀ : s) (silent : (H.pos v₀).u0 = ⊥) :
    Duality e M H (form k) (shift e M (U) eq) := by
  subst χ
  exact duality_of_cohomology e M hp odd H sim
    (column_cohomology e hp M H sim odd rank extra compare v₀ silent)

end ECPoints.Global.Prime.Excision

#print axioms ECPoints.Global.Prime.Excision.duality
#print axioms ECPoints.Global.Prime.Excision.column_duality
