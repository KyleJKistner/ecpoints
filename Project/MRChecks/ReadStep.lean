import MRChecks.Duplicate

/-!
# Construct a step on the actual sigma fields

The old face has z at its anchor. For forcing use all corners having
at least one anchor in D. This contains the old face, the punctured
D-box at the displayed o, and some extra corners at the anchor for o.
The only requirements on the readout are its tag list, the corner
implication and the sampling trials for finite intersections.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.ReadStep
open Set Filter MeasureTheory MRChecks.Relabel MRChecks.Tags MRChecks.Predicate
open MRChecks.Patch MRChecks.Support
open scoped MeasureTheory

variable {ι Ω : Type} [DecidableEq ι]

structure Frame (U : Finset (Tag ι)) (x : Vertex ι) (D : Finset ι) where
  z : ι
  o : ι
  hz : z ∈ D
  ho : o ∉ D
  a : Vertex ι
  hx : ∀ i, (i,x i) ∉ U
  ha : ∀ i, (i,a i) ∉ U
  diff : ∀ i, x i ≠ a i

variable {U : Finset (Tag ι)} {x : Vertex ι} {D : Finset ι} (R : Frame U x D)

def old := (insert R.o D).powerset.filter (fun H => R.z ∈ H)

def need := (insert R.o D).powerset.filter (fun H => (H ∩ D).Nonempty)

theorem one : (old R).Nonempty := by
  refine ⟨{R.z},Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,by simp⟩⟩
  exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem R.hz)

theorem subset : old R ⊆ need R := by
  intro H hH
  obtain ⟨s,m⟩ := Finset.mem_filter.mp hH
  exact Finset.mem_filter.mpr ⟨s,R.z,Finset.mem_inter.mpr ⟨m,R.hz⟩⟩

theorem nonempty : (need R).Nonempty := (one R).mono (subset R)

theorem included (E : Family ι Ω) :
    test E x R.a (need R) ⊆ test E x R.a (old R) :=
  fun _ h H hH => h H (subset R hH)

variable [amb : MeasurableSpace Ω] {C : Tests ι Ω} {μ : Measure Ω}
    {A : Action C μ} {E B : Family ι Ω} [Fintype ι]

theorem previous (e : Regular A U E) :
    Records.Hidden μ C (info C x D) (test E x R.a (old R)) :=
  Patch.hidden e R.hx R.diff _ (one R) fun _ h => ⟨R.z,R.hz,(Finset.mem_filter.mp h).2⟩

theorem other (e : Regular A U E) :
    Records.Hidden μ C (info C x D) (test E x R.a (need R)) := by
  apply Patch.hidden e R.hx R.diff _ (nonempty R)
  intro H h
  obtain ⟨i,hi⟩ := (Finset.mem_filter.mp h).2
  exact ⟨i,(Finset.mem_inter.mp hi).2,(Finset.mem_inter.mp hi).1⟩

def keep := U ∪ tags R.a ∪ (tags x).erase (R.z,x R.z)

theorem misses : (R.z,x R.z) ∉ keep R := by
  simp [keep,R.hx,member,R.diff]

theorem retains {H : Finset ι} (h : H ∈ old R) :
    U ∪ tags (corner x R.a H) ⊆ keep R := by
  rintro ⟨i,n⟩ h'
  rcases Finset.mem_union.mp h' with u|u
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ u)
  obtain rfl := (member _ _ _).mp u
  by_cases hi : i ∈ H
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      ((member _ _ _).mpr (by simp [corner,hi])))
  · have ne : i ≠ R.z := fun g => hi (g.symm ▸ (Finset.mem_filter.mp h).2)
    exact Finset.mem_union_right _ (Finset.mem_erase.mpr
      ⟨by simp [ne],(member _ _ _).mpr (by simp [corner,hi])⟩)

theorem fixed (e : Regular A U E) :
    Invariant (ambient := amb) μ C (test E x R.a (old R)) (keep R) := by
  intro σ h
  obtain ⟨hs,fix⟩ := permitted h
  refine ⟨A.act σ,fun Y m => (A.pres σ hs).measure_preimage m.nullMeasurableSet,?_,A.basic _ hs⟩
  have ev : ∀ᵐ z ∂μ, ∀ H : old R, (A.act σ z ∈ E (corner x R.a H.val)) =
      (z ∈ E (corner x R.a H.val)) := by
    apply ae_all_iff.mpr
    intro H
    have u : Fixes σ U := fun j hj => fix j (Finset.mem_union_left _ (Finset.mem_union_left _ hj))
    have eq : move σ (corner x R.a H.val) = corner x R.a H.val := by
      funext i
      exact congrArg Prod.snd (fix (i,corner x R.a H.val i) (retains R H.property
        (Finset.mem_union_right _ ((member _ _ _).mpr rfl))))
    have v := e.cov σ hs u (corner x R.a H.val)
    rw [eq] at v
    exact v
  filter_upwards [ev] with z hz
  exact propext ⟨fun f H h => (hz ⟨H,h⟩) ▸ f H h,fun f H h => (hz ⟨H,h⟩).symm ▸ f H h⟩

variable (p : ℕ) [Fact p.Prime]

structure Evidence (C : Tests ι Ω) (μ : Measure Ω) (E B : Family ι Ω)
    (R : Frame U x D) (p : ℕ) [Fact p.Prime] where
  F : Set Ω
  mask : ∃ I, (R.o,x R.o) ∉ I ∧ F ∈ C I
  force : test E x R.a (need R) ∩ B x ≤ᵐ[μ] F
  sampling : ∀ Y ∈ groupPieces C x D, Sampling.attainable p
    (∫ z in Y, Cylinder.centered F (test E x R.a (old R)) (1/(p:ℝ)) z ∂μ)

variable [IsProbabilityMeasure μ]

def build (gen : Generated (ambient := amb) C) (e : Regular A U E)
    (b : Regular A ∅ B) (d : Evidence C μ E B R p) :
    Records.Step μ C p (B x) (E x) (info C x D) (info C x ↑(insert R.o D)) where
  cylinder := groupPieces C x D
  gen := rfl
  pi := Tags.pi C x D
  all := Piece.all
  F := d.F
  next := by
    obtain ⟨I,off,h⟩ := d.mask
    exact basic C _ _ (Finset.mem_insert_self _ _) off h
  O := test E x R.a (old R)
  old := previous R e
  required := test E x R.a (need R)
  corners := other R e
  sub := Eventually.of_forall (included R E)
  force := d.force
  sampling := d.sampling
  copies := Duplicate.copies e (successful gen b p D ↑(insert R.o D))
    R.hx R.ha R.diff (insert R.o D) _ (fun H h => Finset.mem_powerset.mp
      (Finset.mem_filter.mp h).1)

theorem wins_here (gen : Generated (ambient := amb) C) (e : Regular A U E)
    (b : Regular A ∅ B) (d : Evidence C μ E B R p) :
    E x ≤ᵐ[μ] wins μ (p:ℝ) (info C x D) (info C x ↑(insert R.o D)) (B x) :=
  Records.success μ C p _ _ _ _ gen (build R p gen e b d) (bounded C _ _ gen)
    (incl C x (Finset.coe_subset.mpr (Finset.subset_insert _ _))) (b.meas x)

end MRChecks.ReadStep
#print axioms MRChecks.ReadStep.wins_here
