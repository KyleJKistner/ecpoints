import MRChecks.Conductor
import MRChecks.Points

/-!
# Full point equality from conductor estimates

The family gives genuine additive point subgroups and their Galois
action. The fixed-point incidence assumption is supplied for each
nonrational geometric point individually by the conductor count.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.PointDensity
open MeasureTheory Filter MRChecks.Points
open scoped Topology

variable {P I X : Type} [AddCommGroup P] [MeasurableSpace I]
    (D : Family P I) (f : Filter X) (μ : X → Measure I)
    [∀ x, IsProbabilityMeasure (μ x)]

def rank (x : X) := (μ x).real (newRank D)
def fixed (x : X) := (μ x).real (equal D)
def hit (y : P) := {i | y ∈ D.points i}

def Thin : Prop := ∀ y ∉ D.base, Tendsto (fun x => (μ x).real (hit D y)) f (𝓝 0)

omit [∀ x, IsProbabilityMeasure (μ x)] in
/-- For instance take t = log X and use the drop of at least one in
the integer order of the pole for any proper subgroup of the target. -/
theorem from_counts (t : X → ℝ) (ht : Tendsto t f atTop)
    (bound : ∀ y ∉ D.base, ∃ C : ℝ, ∀ᶠ x in f, (μ x).real (hit D y) * t x ≤ C) :
    Thin D f μ := by
  intro y hy
  obtain ⟨C,h⟩ := bound y hy
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
    ((tendsto_const_nhds (x := C)).div_atTop ht)
  filter_upwards [ht.eventually (eventually_gt_atTop (0:ℝ)),h] with x hx hb
  exact (le_div_iff₀ hx).mpr hb

theorem compare (thin : Thin D f μ) :
    ∃ remainder : X → ℝ, Tendsto remainder f (𝓝 0) ∧
      ∀ x, 1 - (rank D μ x + remainder x) ≤ fixed D μ x ∧ fixed D μ x ≤ 1 := by
  obtain ⟨s,ns,h⟩ := finite_list D
  refine ⟨fun x => ∑ y ∈ s, (μ x).real (hit D y),?_,?_⟩
  · have lim := tendsto_finsetSum s (fun y hy => thin y (ns y hy))
    simpa using lim
  intro x
  have sub : Set.univ ⊆ equal D ∪ (newRank D ∪ ⋃ y ∈ s, hit D y) := by
    intro i _
    by_cases e : i ∈ equal D
    · exact Or.inl e
    right
    by_cases r : i ∈ newRank D
    · exact Or.inl r
    obtain ⟨y,hy,hi⟩ := h i r e
    exact Or.inr (Set.mem_biUnion hy hi)
  have cc := (measureReal_mono (μ := μ x) sub (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  rw [probReal_univ] at cc
  have le := measureReal_mono (μ := μ x) (Set.subset_univ (equal D)) (measure_ne_top _ _)
  rw [probReal_univ] at le
  refine ⟨sub_le_iff_le_add.mpr ?_,le⟩
  exact cc.trans (add_le_add le_rfl ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_biUnion_finset_le _ _))))

variable (p : ℕ) [Fact p.Prime]

/-- No separate comparison between rank growth and point equality is
assumed. The arithmetic exposure and array inputs are still required. -/
theorem stable (hp : 2 < p) (thin : Thin D f μ)
    (data : Conductor.Input f p (rank D μ)) :
    Tendsto (fixed D μ) f (𝓝 1) := by
  obtain ⟨rem,zero,h⟩ := compare D f μ thin
  exact Conductor.stability f p hp (fixed D μ) rem
    (Eventually.of_forall (fun _ => measureReal_nonneg)) zero (Eventually.of_forall h) data

/-- Density one persists after imposing any positive-proportion local
specifications. Only the main event must be measurable. -/
theorem restrict_event (E : Set I) (B : X → Set I) (me : MeasurableSet E)
    (one : Tendsto (fun x => (μ x).real E) f (𝓝 1))
    {γ : ℝ} (pos : 0 < γ) (lower : ∀ᶠ x in f, γ ≤ (μ x).real (B x)) :
    Tendsto (fun x => (μ x).real (E ∩ B x) / (μ x).real (B x)) f (𝓝 1) := by
  have none : Tendsto (fun x => (μ x).real Eᶜ) f (𝓝 0) := by
    simp_rw [measureReal_compl me,probReal_univ]
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub one
  have bound : Tendsto (fun x => 1 - (μ x).real Eᶜ / γ) f (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (none.div_const γ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' bound tendsto_const_nhds
  · filter_upwards [lower] with x hx
    have sub : B x ⊆ (E ∩ B x) ∪ Eᶜ := by
      intro i hi
      by_cases h : i ∈ E
      · exact Or.inl ⟨h,hi⟩
      · exact Or.inr h
    have bound' := (measureReal_mono (μ := μ x) sub (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
    apply le_trans (sub_le_sub_left (div_le_div_of_nonneg_left
      (measureReal_nonneg (μ := μ x) (s := Eᶜ)) pos hx) 1)
    rw [le_div_iff₀ (pos.trans_le hx),sub_mul,one_mul,div_mul_cancel₀ _ (pos.trans_le hx).ne']
    linarith
  · filter_upwards [lower] with x hx
    exact (div_le_one (pos.trans_le hx)).mpr
      (measureReal_mono Set.inter_subset_right (measure_ne_top _ _))

theorem specified (hp : 2 < p) (B : X → Set I) (me : MeasurableSet (equal D))
    {γ : ℝ} (pos : 0 < γ) (lower : ∀ᶠ x in f, γ ≤ (μ x).real (B x))
    (t : X → ℝ) (ht : Tendsto t f atTop)
    (bound : ∀ y ∉ D.base, ∃ C : ℝ, ∀ᶠ x in f, (μ x).real (hit D y) * t x ≤ C)
    (data : Conductor.Input f p (rank D μ)) :
    Tendsto (fun x => (μ x).real (equal D ∩ B x) / (μ x).real (B x)) f (𝓝 1) :=
  restrict_event f μ _ _ me
    (stable D f μ p hp (from_counts D f μ t ht bound) data) pos lower

end MRChecks.PointDensity
#print axioms MRChecks.PointDensity.specified
#print axioms MRChecks.PointDensity.stable
