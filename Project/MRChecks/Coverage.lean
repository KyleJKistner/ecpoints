import MRChecks.Recenter

/-!
# Eligibility from the finite record alphabet

Separate the observed subspace of all slots from the spaces spanned
by individual face records. The latter are computed from their positive
supports. Index I distinguishes possible joint observations.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Coverage
open Set Filter MeasureTheory MRChecks.Relabel MRChecks.Tags MRChecks.Predicate
open MRChecks.Patterns MRChecks.SpanSupport MRChecks.Recenter
open scoped MeasureTheory

variable {ι Ω L : Type} [DecidableEq ι] [amb : MeasurableSpace Ω]
    {μ : Measure Ω} {C : Tests ι Ω} {A : Action C μ} {x : Vertex ι}
    {E : Family ι Ω} {O : Record ι Ω L} {r : Cut A x E} {Z target : Set Ω}

structure Grid (O : Record ι Ω L) (r : Cut A x E) (Z target : Set Ω) where
  S : Type
  [finite : Fintype S]
  [dec : DecidableEq S]
  K : Type
  [fieldK : Field K]
  V : Type
  [add : AddCommGroup V]
  [scalar : Module K V]
  I : Type
  [count : Countable I]
  tags : S → Finset (Tag ι)
  inj : Function.Injective tags
  H : S → Finset ι
  values : S → L → Set V
  record : Ω → I
  joint : I → Submodule K (S → V)
  project : ∀ j, ∃ v a, Clean r.aux (H j) v a ∧
    Z ≤ᵐ[μ] Patch.all r.event v a (H j) ∧ ∀ᵐ z ∂μ, z ∈ Z →
      ∀ y ∈ joint (record z), y j ∈ Submodule.span K (values j (O (H j) v a z))
  diagrams : ∀ i, 0 < μ (Z ∩ {z | record z = i}) →
    ∀ j, (∀ l, values j l = ∅) ∨
      Nonempty (Diagram O r tags H values (joint i) (Z ∩ {z | record z = i}) j)
  rule : ∀ i, Joint.isolates (spaces O r H values K) (joint i) →
    Z ∩ {z | record z = i} ≤ᵐ[μ] target

attribute [instance] Grid.finite Grid.dec Grid.fieldK Grid.add Grid.scalar Grid.count

theorem projections [Finite L] (g : Grid O r Z target)
    (i : g.I) (h : 0 < μ (Z ∩ {z | g.record z = i})) (y : g.S → g.V)
    (hy : y ∈ g.joint i) (j : g.S) : y j ∈ spaces O r g.H g.values g.K j := by
  obtain ⟨v,a,clean,all,project⟩ := g.project j
  have seenHere := recorded O r clean
  obtain ⟨z,⟨hz,eq⟩,⟨box,pm⟩,support⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    h.ne' (ae_restrict_of_ae ((all.and project).and seenHere))
  apply Submodule.span_mono _ (pm hz y (show y ∈ g.joint (g.record z) from
    (show g.record z = i from eq).symm ▸ hy))
  intro t ht
  exact ⟨_,support (box hz),ht⟩

theorem implies [Finite L] (stable : Fixed O r) (g : Grid O r Z target) : Z ≤ᵐ[μ] target := by
  apply eligible stable g.inj Z target g.record g.joint (projections g) _ g.rule
  intro i h j
  rcases g.diagrams i h j with none|d
  · exact Or.inl none
  · exact Or.inr (center d.some)

end MRChecks.Coverage
#print axioms MRChecks.Coverage.implies
