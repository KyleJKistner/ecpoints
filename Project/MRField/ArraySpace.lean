import MRChecks.ArrayLaw

/-!
# A common countable list of records

A record can query a vertex, a face, or an ordered tuple of tags of
arbitrary finite length. The natural-number field allows many questions
on the same tuple. Different finite experiments may have different
option spaces.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Arrays
open Set Filter MeasureTheory Topology
open MRChecks MRChecks.Relabel MRChecks.Tags
open scoped Classical MeasureTheory
variable {k : ℕ} {ι Γ L Y : Type}


abbrev Key (ι : Type) :=
  Vertex ι ⊕ (Finset ι × Vertex ι × Vertex ι) ⊕ (ℕ × List (Tag ι))

def cell (x : Vertex ι) : Key ι := .inl x
def face (H : Finset ι) (x a : Vertex ι) : Key ι := .inr (.inl (H,x,a))
def query (n : ℕ) (t : List (Tag ι)) : Key ι := .inr (.inr (n,t))

def relabel (σ : Perm ι) : Key ι → Key ι
  | .inl x => cell (move σ x)
  | .inr (.inl (H,x,a)) => face H (move σ x) (move σ a)
  | .inr (.inr (n,t)) => query n (t.map σ)

theorem cancel {σ : Perm ι} (h : Directions σ) (w : Key ι) :
    relabel σ.symm (relabel σ w) = w := by
  rcases w with x | (⟨H,x,a⟩ | ⟨n,t⟩)
  · simp [relabel,cell,undo h]
  · simp [relabel,face,undo h]
  · simp [relabel,query,List.map_map,Function.comp_def]

variable [DecidableEq ι] [Fintype ι]

def used : Key ι → Finset (Tag ι)
  | .inl x => Predicate.tags x
  | .inr (.inl (H,x,a)) => Predicate.tags x ∪ H.image (fun i => (i,a i))
  | .inr (.inr (_,t)) => t.toFinset

theorem used_move {σ : Perm ι} (h : Directions σ) (w : Key ι) :
    used (relabel σ w) = (used w).image σ := by
  rcases w with x | (⟨H,x,a⟩ | ⟨n,t⟩)
  · simp only [relabel,cell,used,Predicate.tags,Finset.image_image,Function.comp_def,tag h]
  · simp only [relabel,face,used,Predicate.tags,Finset.image_union,Finset.image_image,
      Function.comp_def,tag h]
  · ext u
    simp [relabel,query,used]

abbrev Space (ι Y : Type) := Key ι → Y

def Agree (I : Finset (Tag ι)) (x y : Space ι Y) : Prop :=
  ∀ w, used w ⊆ I → x w = y w

theorem Agree.down {I J : Finset (Tag ι)} {x y : Space ι Y} (h : Agree J x y)
    (hi : I ⊆ J) : Agree I x y :=
  fun w ht => h w (ht.trans hi)

variable (ι Y) [TopologicalSpace Y]

def tests : Tests ι (Space ι Y) := fun I =>
  {E | IsClopen E ∧ ∀ x y : Space ι Y, Agree I x y → (x ∈ E ↔ y ∈ E)}

variable {ι Y}

theorem coordinate [DiscreteTopology Y] (w : Key ι) (s : Set Y) :
    (fun x : Space ι Y => x w) ⁻¹' s ∈ tests ι Y (used w) := by
  refine ⟨(isClopen_discrete s).preimage (continuous_apply w),?_⟩
  intro x y h
  change x w ∈ s ↔ y w ∈ s
  rw [h w (Finset.Subset.refl _)]

theorem ring : IsSetRing (cylinders (tests ι Y)) := by
  refine ⟨⟨∅,isClopen_empty,fun _ _ _ => Iff.rfl⟩,?_,?_⟩
  · rintro s t ⟨I,hs,h⟩ ⟨J,ht,g⟩
    exact ⟨I ∪ J,hs.union ht,fun x y e => or_congr
      (h x y (e.down Finset.subset_union_left)) (g x y (e.down Finset.subset_union_right))⟩
  · rintro s t ⟨I,hs,h⟩ ⟨J,ht,g⟩
    refine ⟨I ∪ J,?_,fun x y e => and_congr
      (h x y (e.down Finset.subset_union_left))
      (not_congr (g x y (e.down Finset.subset_union_right)))⟩
    rw [sdiff_eq]
    exact hs.inter ht.compl

theorem generated [MeasurableSpace Y] [BorelSpace Y] [DiscreteTopology Y] [Finite Y] :
    Generated (tests ι Y) := by
  have hm (I) (E) (he : E ∈ tests ι Y I) : MeasurableSet E := he.1.isOpen.measurableSet
  refine ⟨ring,⟨∅,isClopen_univ,fun _ _ _ => Iff.rfl⟩,le_antisymm ?_ ?_,hm⟩
  · apply iSup_le
    intro w
    apply measurable_iff_comap_le.mp
    exact fun s _ => MeasurableSpace.measurableSet_generateFrom ⟨used w,coordinate w s⟩
  · exact MeasurableSpace.generateFrom_le fun _ ⟨I,h⟩ => hm I _ h

end MRField.Arrays
#print axioms MRField.Arrays.generated
