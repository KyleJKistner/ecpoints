import MRChecks.Tags

/-!
# Equivariant vertex events, including failures of a step

Keep a finite auxiliary set. An event can use all of the records and
may be invariant only up to null sets. At invalid assignments (collisions
with the auxiliary tags) one may use the empty set.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Predicate
open Set Filter MeasureTheory MRChecks.Relabel MRChecks.Tags MRChecks.Blocks
open MRChecks.Support MRChecks.Conclusion
open scoped MeasureTheory

abbrev Family (ι Ω : Type) := Vertex ι → Set Ω
variable {ι Ω : Type} [DecidableEq ι] [amb : MeasurableSpace Ω]
    {C : Tests ι Ω} {μ : Measure Ω} (A : Action C μ)
    {U V : Finset (Tag ι)} {E F : Family ι Ω}

structure Regular (U : Finset (Tag ι)) (E : Family ι Ω) : Prop where
  meas : ∀ x, MeasurableSet (E x)
  cov : ∀ σ, Directions σ → Fixes σ U → ∀ x, A.act σ ⁻¹' E x =ᵐ[μ] E (move σ x)

variable {A}

theorem larger (h : Regular A U E) (le : U ⊆ V) : Regular A V E :=
  ⟨h.meas,fun σ hs f => h.cov σ hs (fun z hz => f z (le hz))⟩

theorem joint (h : Regular A U E) (f : Regular A U F) :
    Regular A U (fun x => E x ∩ F x) := by
  refine ⟨fun x => (h.meas x).inter (f.meas x),?_⟩
  intro σ hs fix x
  filter_upwards [h.cov σ hs fix x,f.cov σ hs fix x] with z hz zy
  exact congrArg₂ And hz zy

theorem failure (h : Regular A U E) (f : Regular A U F) :
    Regular A U (fun x => E x \ F x) := by
  refine ⟨fun x => (h.meas x).diff (f.meas x),?_⟩
  intro σ hs fix x
  filter_upwards [h.cov σ hs fix x,f.cov σ hs fix x] with z hz zy
  exact congrArg₂ And hz (congrArg Not zy)

theorem same (h : Regular A U E) {σ : Perm ι} (hs : Directions σ) (fix : Fixes σ U)
    (x : Vertex ι) : μ (E (move σ x)) = μ (E x) := by
  rw [← measure_congr (h.cov σ hs fix x)]
  exact (A.pres σ hs).measure_preimage (h.meas x).nullMeasurableSet

variable [Fintype ι]

def tags (x : Vertex ι) : Finset (Tag ι) := Finset.univ.image (fun i => (i,x i))

theorem member (x : Vertex ι) (i : ι) (n : ℕ) : (i,n) ∈ tags x ↔ n = x i := by
  simp [tags,eq_comm]

theorem invariant (h : Regular A U E) (x : Vertex ι) :
    Invariant (ambient := amb) μ C (E x) (U ∪ tags x) := by
  intro σ hp
  obtain ⟨hs,hf⟩ := permitted hp
  have hU : Fixes σ U := fun z hz => hf z (Finset.mem_union_left _ hz)
  have eq : move σ x = x := by
    funext i
    exact congrArg Prod.snd (hf (i,x i) (Finset.mem_union_right _
      ((member _ _ _).mpr rfl)))
  refine ⟨A.act σ,fun D hd => (A.pres σ hs).measure_preimage hd.nullMeasurableSet,
    ?_,A.basic σ hs⟩
  simpa only [eq] using h.cov σ hs hU x

theorem hidden (h : Regular A U E) {x y : Vertex ι} {i : ι} {D : Set ι} (hi : i ∈ D)
    (aux : (i,x i) ∉ U) (away : x i ≠ y i) : Records.Hidden μ C (info C x D) (E y) := by
  refine .missing _ (h.meas _) (U ∪ tags y) {(i,x i)} ?_ (invariant h y) ?_
  · simpa [Finset.disjoint_singleton_right,member,aux]
  · intro I S disj hs
    exact basic C x D hi (Finset.disjoint_singleton_right.mp disj) hs

variable [IsProbabilityMeasure μ]

omit [Fintype ι] in
theorem successful (gen : Generated (ambient := amb) C)
    (h : Regular A ∅ E) (p : ℝ) (D T : Set ι) :
    Regular A ∅ (fun x => wins μ p (info C x D) (info C x T) (E x)) := by
  refine ⟨fun x => bounded C x D gen _ (wins_meas μ _ _ _ _),?_⟩
  intro σ hs fix x
  exact Transport.step μ _ (A.pres _ hs) p (transported C x D μ A gen hs)
    (transported C x T μ A gen hs) (h.meas x) (h.meas _) (h.cov _ hs fix x)

theorem low_event {k : ℕ} {C : Tests (Fin k) Ω} {A : Action C μ}
    (gen : Generated (ambient := amb) C) {B : Family (Fin k) Ω} (h : Regular A ∅ B)
    (p : ℝ) (M cap : ℕ) :
    Regular A ∅ (fun x => low μ p (chain C x) (B x) k M cap) := by
  refine ⟨fun x => Transport.measurable μ p _ (fun _ _ => bounded C x _ gen) (h.meas x) _ _ _,?_⟩
  intro σ hs fix x
  exact Transport.small μ _ (A.pres _ hs) p _ _ (h.meas x) (h.meas _)
    (h.cov _ hs fix x) (fun _ _ => transported C x _ μ A gen hs) k M cap

end MRChecks.Predicate
#print axioms MRChecks.Predicate.hidden
#print axioms MRChecks.Predicate.low_event
