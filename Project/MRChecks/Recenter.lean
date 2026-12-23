import MRChecks.SpanSupport
import Mathlib.Logic.Equiv.Prod

/-!
# Treating an arbitrary slot as the variable vertex

The new auxiliary indices are obtained by moving the remaining grid,
so they do not collide with the displayed vertex. All named tags can be
shared between several faces. A tag is fixed only when not variable.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Recenter
open Set Filter MeasureTheory MRChecks.Relabel MRChecks.Tags MRChecks.Predicate
open MRChecks.Patterns MRChecks.SpanSupport
open scoped MeasureTheory

variable {ι Ω L S K V : Type} [DecidableEq ι] [amb : MeasurableSpace Ω]
    {μ : Measure Ω} {C : Tests ι Ω} {A : Action C μ} {x : Vertex ι}
    {E : Family ι Ω} {O : Record ι Ω L} {r : Cut A x E}
    [Field K] [AddCommGroup V] [Module K V] {tags : S → Finset (Tag ι)}
    {H : S → Finset ι} {vals : S → L → Set V}
    {J : Submodule K (S → V)} {Y : Set Ω} {j : S}

omit [DecidableEq ι] in
theorem relocate {U : Finset (Tag ι)} {x y : Vertex ι}
    (hx : ∀ i, (i,x i) ∉ U) (hy : ∀ i, (i,y i) ∉ U) :
    ∃ σ, Directions σ ∧ Fixes σ U ∧ move σ x = y := by
  let σ := Equiv.prodCongrRight (fun i => Equiv.swap (x i) (y i))
  refine ⟨σ,fun _ => rfl,?_,?_⟩
  · rintro ⟨i,n⟩ h
    have a : n ≠ x i := fun e => hx i (e ▸ h)
    have b : n ≠ y i := fun e => hy i (e ▸ h)
    simp [σ,Equiv.swap_apply_of_ne_of_ne a b]
  · funext i
    simp [move,σ]

omit [DecidableEq ι] in
theorem reverse_fix {U : Finset (Tag ι)} {σ : Perm ι} (h : Fixes σ U) :
    Fixes σ.symm U := by
  intro z hz
  exact (σ.symm_apply_eq.mpr (h z hz).symm)

def named {N : Type} [Fintype N] (u : N → Tag ι) := Finset.univ.image u

structure Diagram (O : Record ι Ω L) (r : Cut A x E) (tags : S → Finset (Tag ι))
    (H : S → Finset ι) (vals : S → L → Set V) (J : Submodule K (S → V)) (Y : Set Ω) (j : S) where
  N : Type
  [finite : Fintype N]
  y : Vertex ι
  free : ∀ i, (i,y i) ∉ r.aux
  u : N → Tag ι
  off : ∀ i n, (i,y i) ≠ u n
  atGrid : (N → Tag ι) → Family ι Ω
  measurable : ∀ u v, MeasurableSet (atGrid u v)
  equivariant : ∀ σ, Directions σ → Fixes σ r.aux → ∀ u v,
    A.act σ ⁻¹' atGrid u v =ᵐ[μ] atGrid (σ ∘ u) (move σ v)
  here : Y ≤ᵐ[μ] r.event y ∩ atGrid u y
  identity : ∀ τ, Directions τ → Fixes τ r.aux → ∀ v a,
    Clean (r.aux ∪ named (τ ∘ u)) (H j) v a → ∀ᵐ t ∂μ,
    t ∈ Patch.all (fun z => r.event z ∩ atGrid (τ ∘ u) z) v a (H j) →
    ∀ w ∈ vals j (O (H j) v a t), Extracts tags J j w

attribute [instance] Diagram.finite

theorem center (d : Diagram O r tags H vals J Y j) : Nonempty (Gate O r tags H vals J Y j) := by
  obtain ⟨σ,hs,fix,eq⟩ := relocate r.off d.free
  let v := σ.symm ∘ d.u
  have ov (i) : (i,x i) ∉ named v := by
    intro m
    obtain ⟨n,_,he⟩ := Finset.mem_image.mp m
    apply d.off i n
    rw [← eq,tag hs,← he]
    exact σ.apply_symm_apply _
  have h : Regular A (r.aux ∪ named v) (d.atGrid v) := by
    refine ⟨d.measurable v,?_⟩
    intro κ hk keep z
    have lock : Fixes κ r.aux := fun u hu => keep _ (Finset.mem_union_left _ hu)
    have held : κ ∘ v = v := by
      funext n
      exact keep _ (Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ n)))
    have law := d.equivariant κ hk lock v z
    rw [held] at law
    exact law
  refine ⟨⟨r.aux ∪ named v,by simp [r.off,ov],_,h,σ,hs,?_,?_⟩⟩
  · have e := r.reg.cov σ hs fix x
    have a := d.equivariant σ hs fix v x
    have same : σ ∘ v = d.u := by funext n; exact σ.apply_symm_apply _
    rw [eq] at e
    rw [eq,same] at a
    filter_upwards [d.here,e,a] with z hz he ha
    exact fun y => ⟨he.symm ▸ (hz y).1,ha.symm ▸ (hz y).2⟩
  · intro y a clean
    rw [← Finset.union_assoc,Finset.union_idempotent] at clean
    exact d.identity σ.symm (inverse hs) (reverse_fix fix) y a clean

end MRChecks.Recenter
#print axioms MRChecks.Recenter.center
