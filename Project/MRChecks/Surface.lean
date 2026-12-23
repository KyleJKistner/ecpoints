import MRChecks.Patterns
import MRChecks.Corner
import MRChecks.Compact

/-!
# All required facets in the punctured box

Enumerate the subfaces with at least one fixed anchor in the old set of
directions. These include the whole old face, and the proper faces used
in the reciprocal comparison. Only the fixed finite records are needed
to pass the obstruction to the limiting law.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Surface
open Set Filter MeasureTheory Topology MRChecks.Relabel MRChecks.Tags
open MRChecks.Predicate MRChecks.ReadStep MRChecks.Patterns MRChecks.Patch
open scoped MeasureTheory

variable {ι Ω L X : Type} [DecidableEq ι] {U : Finset (Tag ι)}
    {x : Vertex ι} {D : Finset ι} (R : Frame U x D)

/-- The first entry consists of fixed anchors, the second of varying
directions. All other directions are fixed at the displayed option. -/
abbrev Face := {s : Finset ι × Finset ι //
    s.1 ∈ need R ∧ s.2 ⊆ insert R.o D ∧ Disjoint s.1 s.2}

def atFace (s : Face R) := corner x R.a s.val.1

theorem clean (s : Face R) : Clean U s.val.2 (atFace R s) R.a := by
  constructor
  · intro i
    unfold atFace corner
    split
    · exact R.ha _
    · exact R.hx _
  · intro i hi
    have absent := Finset.disjoint_right.mp s.property.2.2 hi
    exact ⟨R.ha i,by simpa [atFace,corner,absent] using R.diff i⟩

theorem inside (s : Face R) (E : Family ι Ω) :
    test E x R.a (need R) ⊆ Patch.all E (atFace R s) R.a s.val.2 := by
  intro ω good H hH
  have e : corner (atFace R s) R.a H = corner x R.a (s.val.1 ∪ H) := by
    funext i
    by_cases h : i ∈ H <;> simp [corner,atFace,h]
  rw [e]
  obtain ⟨h₁,i,hi⟩ := Finset.mem_filter.mp s.property.1
  obtain ⟨hi,hD⟩ := Finset.mem_inter.mp hi
  exact good _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.union_subset (Finset.mem_powerset.mp h₁) ((Finset.mem_powerset.mp hH).trans
      s.property.2.1)), i, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hi,hD⟩⟩)

variable [Fintype ι] [Finite L] [amb : MeasurableSpace Ω]
    {C : Tests ι Ω} {θ : ProbabilityMeasure Ω} {A : Action C (θ : Measure Ω)}
    {O : Record ι Ω L} {Base : Family ι Ω} (r : Cut A x Base)

def admissible (O : Record ι Ω L) :=
  ⋂ s : Face R, {ω | O s.val.2 (atFace R s) R.a ω ∈ seen O r s.val.2}

theorem admitted (frame : U = r.aux) :
    test r.event x R.a (need R) ≤ᵐ[(θ : Measure Ω)] admissible R r O := by
  have h : ∀ᵐ ω ∂(θ : Measure Ω), ∀ s : Face R,
      ω ∈ Patch.all r.event (atFace R s) R.a s.val.2 →
      O s.val.2 (atFace R s) R.a ω ∈ seen O r s.val.2 := by
    exact ae_all_iff.mpr (fun s => recorded O r (frame ▸ clean R s))
  filter_upwards [h] with ω hω
  exact fun ht => mem_iInter.mpr (fun s => hω s (inside R s _ ht))

variable [TopologicalSpace Ω]

omit amb in
theorem clopen_flag (b : Ω → L) (c : ∀ l, IsClopen {ω | b ω = l}) (t : Set L) :
    IsClopen {ω | b ω ∈ t} := by
  have e : {ω | b ω ∈ t} = ⋃ l : t, {ω | b ω = l} := by
    ext ω
    exact ⟨fun h => mem_iUnion.mpr ⟨⟨_,h⟩,rfl⟩,fun h => by
      obtain ⟨l,hl⟩ := mem_iUnion.mp h
      change b ω ∈ t
      rw [show b ω = l from hl]
      exact l.property⟩
  rw [e]
  exact isClopen_iUnion_of_finite fun _ => c _

theorem closed (c : ∀ H y a l, IsClopen {ω | O H y a ω = l}) :
    IsClopen (admissible R r O) :=
  isClopen_iInter_of_finite (fun _ => clopen_flag _ (c _ _ _) _)

structure Samples (ν : X → ProbabilityMeasure Ω) (f : Filter X) (p : ℕ)
    (O : Record ι Ω L) (B F : Set Ω) where
  flags : ∀ H y a l, IsClopen {ω | O H y a ω = l}
  target : IsClopen B
  errors : X → Set Ω
  rare : Tendsto (fun x => (ν x : Measure Ω).real (errors x)) f (𝓝 0)
  finite : ∀ᶠ y in f, ∀ᵐ ω ∂(ν y : Measure Ω),
    ω ∈ admissible R r O → ω ∈ B → ω ∉ errors y →
    ∃ u₀ u₁ : ZMod p, Corner.Witness R.z (D.erase R.z) u₀ u₁ ∧ (ω ∈ F ↔ u₁ = u₀)

variable [BorelSpace Ω] [HasOuterApproxClosed Ω] {ν : X → ProbabilityMeasure Ω}
    {f : Filter X} [f.NeBot] {B F : Set Ω} {p : ℕ}

theorem force (frame : U = r.aux) (lim : Tendsto ν f (𝓝 θ))
    (cl : IsClopen F) (s : Samples R r ν f p O B F) :
    test r.event x R.a (need R) ∩ B ≤ᵐ[(θ : Measure Ω)] F := by
  have include' : admissible R r O ∩ B ≤ᵐ[(θ : Measure Ω)] F := by
    apply Compact.implication lim ((closed R r s.flags).inter s.target) cl
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ s.rare
    filter_upwards [s.finite] with y hy
    have sub : (admissible R r O ∩ B) \ F ≤ᵐ[(ν y : Measure Ω)] s.errors y := by
      filter_upwards [hy] with ω hω
      rintro ⟨⟨good,target⟩,miss⟩
      by_contra ok
      obtain ⟨u,v,data,m⟩ := hω good target ok
      exact miss (m.mpr (Corner.equal data))
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
  filter_upwards [include',admitted (O := O) R r frame] with ω h h'
  exact fun hz => h ⟨h' hz.1,hz.2⟩

end MRChecks.Surface
#print axioms MRChecks.Surface.force
