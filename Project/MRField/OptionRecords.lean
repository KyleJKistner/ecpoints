import MRField.OptionSymmetry

/-!
# Recording a common observation from the selected options alone

The rules see tagged option values and never their numerical sample
indices. They can ask arbitrary finite-tuple questions in addition to
the distinguished vertex and face records.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Arrays
open Set Filter MeasureTheory Topology
open MRChecks MRChecks.Relabel MRChecks.Tags
open scoped Classical MeasureTheory
variable {k : ℕ} {ι Γ L Y : Type}

variable {X : ι → Type}

structure Rules (X : ι → Type) (Y : Type) where
  vertex : (∀ i, X i) → Y
  box : ∀ H : Finset ι, (∀ i, X i) → (∀ i : H, X i.val) → Y
  extra : ℕ → List (Sigma X) → Y

def entry (z : Options X) (t : Tag ι) : Sigma X := ⟨t.1,z t.1 t.2⟩

def Rules.record (R : Rules X Y) (z : Options X) : Space ι Y
  | .inl x => R.vertex (atPoint X x z)
  | .inr (.inl (H,x,a)) => R.box H (atPoint X x z) (fun i => z i.val (a i.val))
  | .inr (.inr (n,t)) => R.extra n (t.map (entry z))

variable (R : Rules X Y) {σ : Perm ι}

theorem entry_move (h : Directions σ) (z : Options X) :
    entry (permute X σ z) = entry z ∘ σ := by
  funext t
  rcases t with ⟨i,n⟩
  rw [Function.comp_apply,← tag h (fun _ => n) i]
  rfl

theorem Rules.natural (h : Directions σ) (z : Options X) :
    R.record (permute X σ z) = readAfter σ (R.record z) := by
  funext w
  rcases w with x | (⟨H,x,a⟩ | ⟨n,t⟩)
  · rfl
  · rfl
  · simp only [record,readAfter,relabel,query,entry_move h,List.map_map]

variable [Fintype ι] [DecidableEq ι]

def Coincide (I : Finset (Tag ι)) (z w : Options X) : Prop :=
  ∀ i n, (i,n) ∈ I → z i n = w i n

theorem Coincide.point {I : Finset (Tag ι)} {z w : Options X} (hz : Coincide I z w)
    {x : Vertex ι} (hx : Predicate.tags x ⊆ I) : atPoint X x z = atPoint X x w :=
  funext fun i => hz _ _ (hx ((Predicate.member x i _).mpr rfl))

theorem Rules.locality {I : Finset (Tag ι)} {z w : Options X} (hz : Coincide I z w) :
    Agree I (R.record z) (R.record w) := by
  intro q hq
  rcases q with x | (⟨H,x,a⟩ | ⟨n,t⟩)
  · exact congrArg R.vertex (hz.point hq)
  · simp only [used,Finset.union_subset_iff] at hq
    simp only [record,hz.point hq.1]
    congr 1
    funext i
    exact hz _ _ (hq.2 (Finset.mem_image_of_mem _ i.prop))
  · simp only [record]
    apply congrArg (R.extra n)
    refine List.map_congr_left fun u hu => ?_
    exact congrArg (Sigma.mk u.1) (hz u.1 u.2 (hq (List.mem_toFinset.mpr hu)))

variable [MeasurableSpace Y] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    [∀ i, Fintype (X i)]

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_local {I : Finset (Tag ι)} {g : Options X → Y}
    (h : ∀ z w, Coincide I z w → g z = g w) : Measurable g := by
  let p : Options X → ∀ i : I, X i.val.1 := fun z i => z i.val.1 i.val.2
  have mp : Measurable p := measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply i.val.2).comp (measurable_pi_apply i.val.1)
  intro s _
  have e : g ⁻¹' s = p ⁻¹' (p '' (g ⁻¹' s)) := by
    ext z
    refine ⟨fun hz => ⟨z,hz,rfl⟩,?_⟩
    rintro ⟨w,hw,he⟩
    have he' := h w z (fun i n hi => congrFun he ⟨(i,n),hi⟩)
    change g z ∈ s
    rw [← he']
    exact hw
  rw [e]
  exact mp (Set.toFinite _).measurableSet

theorem Rules.measurable : Measurable R.record :=
  measurable_pi_iff.mpr fun q => measurable_local (I := used q)
    fun _ _ h => R.locality h q (Finset.Subset.refl _)

end MRField.Arrays
#print axioms MRField.Arrays.Rules.natural
#print axioms MRField.Arrays.Rules.measurable
