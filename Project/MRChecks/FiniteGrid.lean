import MRChecks.Replacement
import MRChecks.Recenter
import MRChecks.Surface

/-!
# Passing the re-anchoring calculation from actual finite samples

No integral cochains at an infinite array are needed. The only event
tested there is the joint record of a relabeled grid, together with a
face flag. The divided difference identity is checked on finite samples.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.FiniteGrid
open Set Filter MeasureTheory Topology MRChecks.Relabel MRChecks.Tags
open MRChecks.Predicate MRChecks.Patterns MRChecks.SpanSupport MRChecks.Recenter
open scoped MeasureTheory

variable {ι Ω X L S K V : Type} [DecidableEq ι] [amb : MeasurableSpace Ω]
    [TopologicalSpace Ω] {θ : ProbabilityMeasure Ω} {C : Tests ι Ω}
    {A : Action C (θ : Measure Ω)} {x : Vertex ι} {E : Family ι Ω}
    {O : Record ι Ω L} {r : Cut A x E} {ν : X → ProbabilityMeasure Ω} {f : Filter X}

def OnSamples (ν : X → ProbabilityMeasure Ω) (f : Filter X) (src : Set Ω) (ok : Ω → Prop) :=
  ∃ err : X → Set Ω, Tendsto (fun i => (ν i : Measure Ω).real (err i)) f (𝓝 0) ∧
    ∀ᶠ i in f, ∀ᵐ ω ∂(ν i : Measure Ω), ω ∈ src → ω ∉ err i → ok ω

omit amb in
theorem closed_faces (B : Family ι Ω) (y a : Vertex ι) (I : Finset ι)
    (h : ∀ v, IsClopen (B v)) : IsClopen (Patch.all B y a I) := by
  have eq : Patch.all B y a I = ⋂ H : ↥I.powerset, B (Patch.corner y a H.val) := by
    ext ω
    rw [mem_iInter]
    exact ⟨fun u H => u H.val H.property,fun u H hH => u ⟨H,hH⟩⟩
  rw [eq]
  exact isClopen_iInter_of_finite fun _ => h _

variable [Field K] [AddCommGroup V] [Module K V] {tags : S → Finset (Tag ι)}
    {H : S → Finset ι} {vals : S → L → Set V} {J : Submodule K (S → V)}
    {Y : Set Ω} {j : S}

structure Copies (ν : X → ProbabilityMeasure Ω) (f : Filter X)
    (O : Record ι Ω L) (r : Cut A x E) (tags : S → Finset (Tag ι))
    (H : S → Finset ι) (vals : S → L → Set V) (J : Submodule K (S → V)) (Y : Set Ω) (j : S) where
  N : Type
  [finite : Fintype N]
  y : Vertex ι
  free : ∀ i, (i,y i) ∉ r.aux
  u : N → Tag ι
  off : ∀ i n, (i,y i) ≠ u n
  atGrid : (N → Tag ι) → Family ι Ω
  clopen : ∀ u v, IsClopen (atGrid u v)
  equivariant : ∀ σ, Directions σ → Fixes σ r.aux → ∀ u v,
    A.act σ ⁻¹' atGrid u v = atGrid (σ ∘ u) (move σ v)
  here : Y ≤ᵐ[(θ : Measure Ω)] r.event y ∩ atGrid u y
  values : ∀ τ, Directions τ → Fixes τ r.aux → ∀ v a,
    Clean (r.aux ∪ named (τ ∘ u)) (H j) v a →
    OnSamples ν f (Patch.all (atGrid (τ ∘ u)) v a (H j) ∩
      {ω | O (H j) v a ω ∈ seen O r (H j)}) (fun ω =>
      ∀ w ∈ vals j (O (H j) v a ω), Nonempty (Replacement.Raw tags J j w))

attribute [instance] Copies.finite
variable [BorelSpace Ω] [HasOuterApproxClosed Ω] [f.NeBot] (lim : Tendsto ν f (𝓝 θ))

include lim in
theorem transfer {F T : Set Ω} (a : IsClopen F) (b : IsClopen T)
    (h : OnSamples ν f F (fun z => z ∈ T)) : F ≤ᵐ[(θ : Measure Ω)] T := by
  obtain ⟨err,rare,he⟩ := h
  apply Compact.implication lim a b
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ rare
  filter_upwards [he] with y hy
  have sub : F \ T ≤ᵐ[(ν y : Measure Ω)] err y := by
    filter_upwards [hy] with ω ok
    rintro ⟨i,out⟩
    by_contra ne
    exact out (ok i ne)
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)

variable [Finite L] (flags : ∀ H v a l, IsClopen {ω | O H v a ω = l})

def diagram (g : Copies ν f O r tags H vals J Y j) :
    Diagram O r tags H vals J Y j where
  N := g.N
  y := g.y
  free := g.free
  u := g.u
  off := g.off
  atGrid := g.atGrid
  measurable := fun n v => (g.clopen n v).isOpen.measurableSet
  equivariant := fun σ d h u v => Filter.EventuallyEq.of_eq (g.equivariant σ d h u v)
  here := g.here
  identity := by
    intro τ dt ft v a clean
    have c : Clean r.aux (H j) v a :=
      ⟨fun i e => clean.1 _ (Finset.mem_union_left _ e),
        fun i h => ⟨fun e => (clean.2 i h).1 (Finset.mem_union_left _ e),(clean.2 i h).2⟩⟩
    let good := {l | ∀ w ∈ vals j l, Nonempty (Replacement.Raw tags J j w)}
    have ev := transfer lim
      ((closed_faces _ v a (H j) (g.clopen (τ ∘ g.u))).inter
        (Surface.clopen_flag _ (flags _ v a) (seen O r (H j))))
      (Surface.clopen_flag _ (flags (H j) v a) good) (g.values τ dt ft v a clean)
    filter_upwards [ev,recorded O r c] with ω le rec
    intro h w hw
    have witness := le ⟨fun B hb => (h B hb).2,rec (fun B hb => (h B hb).1)⟩
    exact Replacement.extract _ _ _ _ (witness w hw).some

end MRChecks.FiniteGrid
#print axioms MRChecks.FiniteGrid.transfer
#print axioms MRChecks.FiniteGrid.diagram
