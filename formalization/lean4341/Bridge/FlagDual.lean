import Bridge.Hyperbolic

/-!
# Compact separation for a possibly nonsplit two-step filtration

The only inputs about the small coefficient's global localization
are H² injectivity and a lower bound on the image dimension in H¹.
The two local adjoints will be discharged from local field duality.
No scalar trace injectivity, compact exactness or perfectness of a
compact small-coefficient test is hypothesized.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7600

namespace ECPoints.Global.Flag
open Selmer Primitive Boundary Bar ResidualRows ContinuousFibre ContinuousTail ArithDual
open ScalarRealization.Compact Subcomplex
open OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP (SES)
open Function Module Representation
open scoped Topology

variable {k Γ S V W : Type} [Field k] [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {μ : Representation k Γ V} {ν : Representation k Γ W}
  {A : Sites Γ S} [∀ v, TopologicalSpace (A.D v)]
  (G : Diagram A μ (𝓝) (fun _ => 𝓝)) (J : Diagram A ν (𝓝) (fun _ => 𝓝))

/-- Precisely the two ordinary inputs at enlarged support. -/
structure Ordinary (G : Diagram A μ (𝓝) (fun _ => 𝓝)) : Prop where
  two : Injective (restrictionH2 G)
  one : finrank k (LocalH1 A μ (fun _ => 𝓝)) ≤
    2 * finrank k (LinearMap.range (Row.locate G))

variable [StarRing k] [TrivialStar k] {χ : Γ →* k}
  (B : V ≃ₗ[k] Module.Dual k V) (symm : ∀ x y, B x y = B y x)
  (sim : ∀ g x y, B (μ g x) (μ g y) = χ g * B x y)
  {F : Translation.Form k W}
  (s : ∀ g x y, F.pair (ν g x) (ν g y) = χ g * F.pair x y)
  {tr : A.Top k →ₗ[k] k} (kill : Descends A χ tr (𝓝) (fun _ => 𝓝))
  (i : IntertwiningMap μ ν) (q : IntertwiningMap ν μ)
  (adj : ∀ x y, F.pair (i x) y = B x (q y))

omit [TopologicalSpace Γ] in
include adj symm in
theorem first_adj (x : W) (y : V × V) :
    (Hyper.form B).pair (((Hyper.left μ).comp q) x) y =
    F.pair x (((-i).comp (Hyper.second μ)) y) := by
  change (Hyper.form B).pair (q x,0) y = F.pair x (-(i y.2))
  rw [Hyper.cross,F.skew]
  have e : F.pair (-(i y.2)) x = -F.pair (i y.2) x := by
    simpa using F.smul (-1) (i y.2) x
  rw [e,star_trivial,neg_neg,adj,symm]

omit [TopologicalSpace Γ] in
include adj in
theorem second_adj (x : V × V) (y : W) :
    F.pair ((i.comp (Hyper.first μ)) x) y =
    (Hyper.form B).pair x (((Hyper.right μ).comp q) y) := by
  change F.pair (i x.1) y = B x.1 (q y) - B 0 x.2
  rw [adj,map_zero,LinearMap.zero_apply,sub_zero]

include adj symm in
theorem first (z : CompactH2 J) (x : LocalH1 A μ (fun _ => 𝓝))
    (h : Row.compact J G q z = connecting G x) (y : PlaceH1 μ (𝓝)) :
    traced J kill s z (Split.one (𝓝) (-i) y) =
    Hyper.localPairing B sim G kill x (Row.locate G y) := by
  have e := Row.trace_adj J (Hyper.doubled G) s (Hyper.scale B sim) kill
    ((Hyper.left μ).comp q) ((-i).comp (Hyper.second μ))
    (first_adj B symm i q adj) z (Split.one (𝓝) (Hyper.right μ) y)
  rw [Row.compact_comp J G,h,Row.connects,Row.trace_conn,Row.locate_comm G] at e
  have he : Split.one (𝓝) ((-i).comp (Hyper.second μ)) (Split.one (𝓝) (Hyper.right μ) y) =
      Split.one (𝓝) (-i) y := by
    obtain ⟨u,rfl⟩ := (placeBoundaries μ (𝓝)).mkQ_surjective y
    rfl
  rw [he] at e
  exact e.symm

include adj in
theorem second (x : LocalH1 A μ (fun _ => 𝓝)) (y : LocalH1 A ν (fun _ => 𝓝)) :
    localAdjoint J.action kill s (Row.onLocal A i x) y =
    Hyper.localPairing B sim G kill x (Row.onLocal A q y) := by
  have e := Row.local_adj (Hyper.doubled G) J (Hyper.scale B sim) s kill
    (i.comp (Hyper.first μ)) ((Hyper.right μ).comp q) (second_adj B i q adj)
    (Row.onLocal A (Hyper.left μ) x) y
  rw [Row.local_comp,Row.local_comp,Row.local_split (Hyper.left μ) (Hyper.first μ)
    (fun _ => rfl)] at e
  exact e

include adj symm in
theorem trace_injective [FiniteDimensional k (LocalH1 A μ (fun _ => 𝓝))]
    (ses : SES i q) (small : Ordinary G)
    (hp : Injective (Hyper.adj B sim G kill)) (hs : Injective (localAdjoint J.action kill s)) :
    Injective (traced J kill s) := by
  have d := small.one
  rw [Row.locate_exact] at d
  exact Chase.injective (connecting G) (connecting J)
    (Row.onLocal A i) (Row.onLocal A q) (Row.compact G J i) (Row.compact J G q)
    (Row.connects G J i) (Row.connects J G q) (Row.onLocal_zero i q ses)
    (Row.compact_exact G J G i q ses) (Row.connecting_onto G small.two)
    (Hyper.localPairing B sim G kill) (localAdjoint J.action kill s)
    (Hyper.local_injective B sim G kill hp) hs (Hyper.local_isotropic B sim G kill) d
    (second G J B sim s kill i q adj) (Row.locate G) (Row.locate J)
    (Split.one (𝓝) (-i)) (traced J kill s) (Row.locate_exact G) (Row.locate_exact J)
    (first G J B symm sim s kill i q adj) (Row.trace_conn J s kill)

end ECPoints.Global.Flag

#print axioms ECPoints.Global.Flag.trace_injective
