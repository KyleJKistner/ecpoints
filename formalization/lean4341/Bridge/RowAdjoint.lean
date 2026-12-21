import Bridge.CompactExact

/-! # Adjoint identities on local and compact classes -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace ECPoints.Global.Row
open Selmer Primitive Boundary Bar ResidualRows ContinuousFibre ContinuousTail ArithDual
open ScalarRealization.Compact Subcomplex
open Function Module Representation
open scoped Topology

variable {k Γ S U V W : Type} [Field k] [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  {ρ : Representation k Γ U} {μ : Representation k Γ V} {ν : Representation k Γ W}
  {A : Sites Γ S} [∀ v, TopologicalSpace (A.D v)]
  (D : Diagram A ρ (𝓝) (fun _ => 𝓝)) (G : Diagram A μ (𝓝) (fun _ => 𝓝))
  (J : Diagram A ν (𝓝) (fun _ => 𝓝))
local infix:25 " ⟶ " => IntertwiningMap

omit [TopologicalSpace Γ] in
theorem local_comp (i : ρ ⟶ μ) (f : μ ⟶ ν) (x : LocalH1 A ρ (fun _ => 𝓝)) :
    onLocal A (f.comp i) x = onLocal A f (onLocal A i x) := by
  obtain ⟨a,rfl⟩ := (localBoundaries A ρ (fun _ => 𝓝)).mkQ_surjective x
  rfl

omit [TopologicalSpace Γ] in
theorem local_split (i : μ ⟶ ν) (r : ν ⟶ μ) (ri : ∀ x, r (i x) = x)
    (x : LocalH1 A μ (fun _ => 𝓝)) : onLocal A r (onLocal A i x) = x := by
  obtain ⟨a,rfl⟩ := (localBoundaries A μ (fun _ => 𝓝)).mkQ_surjective x
  exact congrArg (localBoundaries A μ (fun _ => 𝓝)).mkQ
    (show localOnZ A r (localOnZ A i a) = a from
      Subtype.ext (funext fun v => funext fun g => ri (a.val v g)))

theorem compact_comp (i : ρ ⟶ μ) (f : μ ⟶ ν) (x : CompactH2 D) :
    compact D J (f.comp i) x = compact G J f (compact D G i x) := by
  obtain ⟨a,rfl⟩ := cls_surjective _ _ x
  rfl

theorem locate_comm (i : μ ⟶ ν) (x : PlaceH1 μ (𝓝)) :
    locate J (Split.one (𝓝) i x) = onLocal A i (locate G x) := by
  obtain ⟨a,rfl⟩ := (placeBoundaries μ (𝓝)).mkQ_surjective x
  rfl

variable [StarRing k] [TrivialStar k]
  {f : Translation.Form k V} {F : Translation.Form k W} {χ : Γ →* k}
  (s : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)
  (t : ∀ g x y, F.pair (ν g x) (ν g y) = χ g * F.pair x y)
  {tr : A.Top k →ₗ[k] k} (kill : Descends A χ tr (𝓝) (fun _ => 𝓝))

theorem local_adj (i : μ ⟶ ν) (a : ν ⟶ μ)
    (adj : ∀ x y, F.pair (i x) y = f.pair x (a y))
    (x : LocalH1 A μ (fun _ => 𝓝)) (y : LocalH1 A ν (fun _ => 𝓝)) :
    localAdjoint J.action kill t (onLocal A i x) y =
    localAdjoint G.action kill s x (onLocal A a y) := by
  obtain ⟨u,rfl⟩ := (localBoundaries A μ (fun _ => 𝓝)).mkQ_surjective x
  obtain ⟨v,rfl⟩ := (localBoundaries A ν (fun _ => 𝓝)).mkQ_surjective y
  change tate A ν F tr (localOnZ A i u).val v.val =
    tate A μ f tr u.val (localOnZ A a v).val
  apply congrArg tr
  refine Prod.ext rfl ?_
  funext w g h
  change F.pair (i (u.val w g)) (ν (A.loc w g) (v.val w h)) =
    f.pair (u.val w g) (μ (A.loc w g) (a (v.val w h)))
  rw [adj,a.isIntertwining]

theorem trace_adj (i : μ ⟶ ν) (a : ν ⟶ μ)
    (adj : ∀ x y, F.pair (i x) y = f.pair x (a y))
    (z : CompactH2 G) (x : PlaceH1 ν (𝓝)) :
    traced J kill t (compact G J i z) x = traced G kill s z (Split.one (𝓝) a x) :=
  congrArg (traceClass kill) (cup G J s t i a adj z x)

theorem trace_conn (x : LocalH1 A μ (fun _ => 𝓝)) (y : PlaceH1 μ (𝓝)) :
    traced G kill s (connecting G x) y = localAdjoint G.action kill s x (locate G y) := by
  obtain ⟨u,rfl⟩ := (localBoundaries A μ (fun _ => 𝓝)).mkQ_surjective x
  obtain ⟨v,rfl⟩ := (placeBoundaries μ (𝓝)).mkQ_surjective y
  exact (connecting_cup G s kill u v).symm

end ECPoints.Global.Row

#print axioms ECPoints.Global.Row.trace_adj
#print axioms ECPoints.Global.Row.local_adj
