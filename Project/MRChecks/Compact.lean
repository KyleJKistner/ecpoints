import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Ultrafilter
import MRChecks.Density

/-!
# Taking a law on the infinite array

A lower bound holding frequently in a conductor filter is retained on a
subfilter giving weak convergence. Clopen tests, zero-error implications
between them, and each continuous finite relabeling pass to this limit.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Compact
open MeasureTheory Filter Topology Set
open MRChecks.Windows MRChecks.Blocks MRChecks.Conclusion

variable {X Ω : Type} [m : MeasurableSpace Ω] [TopologicalSpace Ω]
    [T2Space Ω] [BorelSpace Ω] {f : Filter X} (ν : X → ProbabilityMeasure Ω)

theorem obtain_limit [CompactSpace Ω] {R : X → Prop} (freq : ∃ᶠ x in f, R x) :
    ∃ g : Filter X, g.NeBot ∧ g ≤ f ∧ (∀ᶠ x in g, R x) ∧
      ∃ μ, Tendsto ν g (𝓝 μ) := by
  let F := f ⊓ 𝓟 {x | R x}
  have : F.NeBot := frequently_iff_neBot.mp freq
  obtain ⟨μ,h⟩ := exists_clusterPt_of_compactSpace (Filter.map ν F)
  obtain ⟨U,le,lim⟩ := (mapClusterPt_iff_ultrafilter (u:=ν) (F:=F)).mp h
  exact ⟨(U : Filter X),inferInstance,le.trans inf_le_left,
    le_principal_iff.mp (le.trans inf_le_right),μ,lim⟩

variable {ν} {μ : ProbabilityMeasure Ω} (lim : Tendsto ν f (𝓝 μ))

include lim in
omit [T2Space Ω] in
theorem symmetry [f.NeBot] [T2Space (ProbabilityMeasure Ω)]
    {ρ : Ω → Ω} (cont : Continuous ρ)
    (pres : ∀ᶠ x in f, (ν x).map ρ = ν x) :
    ∀ A, MeasurableSet A → (μ : Measure Ω) (ρ ⁻¹' A) = (μ : Measure Ω) A := by
  have eq := tendsto_nhds_unique_of_eventuallyEq
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν μ lim cont) lim pres
  intro A hA
  rw [← ProbabilityMeasure.map_apply' μ cont.measurable.aemeasurable hA,eq]

variable [HasOuterApproxClosed Ω]

include lim in
omit [T2Space Ω] in
theorem mass {E : Set Ω} (hE : IsClopen E) :
    Tendsto (fun i => (ν i : Measure Ω).real E) f (𝓝 ((μ : Measure Ω).real E)) :=
  NNReal.tendsto_coe.mpr (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto lim hE)

include lim in
omit [T2Space Ω] in
theorem implication [f.NeBot] {A B : Set Ω} (ha : IsClopen A) (hb : IsClopen B)
    (err : Tendsto (fun i => (ν i : Measure Ω).real (A \ B)) f (𝓝 0)) :
    A ≤ᵐ[(μ : Measure Ω)] B := by
  have cl : IsClopen (A \ B) := by rw [sdiff_eq]; exact ha.inter hb.compl
  exact ae_le_set.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp (tendsto_nhds_unique (mass lim cl) err))

/-- Supply refinement data for convergent arrays only. All finite laws
may use new alphabets for the random inputs, provided the recorded
indicators use a single compact space for the given scale and gap. -/
theorem realize [CompactSpace Ω] {p : ℕ} [Fact p.Prime] {k M colors cap : ℕ}
    (S : Schedule k M colors) {a : ℝ} {R : X → Prop} (freq : ∃ᶠ x in f, R x)
    (B : Set Ω) (hB : IsClopen B)
    (ε : X → ℝ) (negligible : Tendsto ε f (𝓝 0))
    (keep : ∀ᶠ x in f, R x → a ≤ (ν x : Measure Ω).real B + ε x)
    (seq : Order k → ℕ → MeasurableSpace Ω)
    (inc : ∀ w i, i < k → seq w i ≤ seq w (i+1)) (top : ∀ w i, i ≤ k → seq w i ≤ m)
    (data : ∀ (g : Filter X) [g.NeBot], g ≤ f → (∀ᶠ x in g, R x) →
       ∀ μ : ProbabilityMeasure Ω, Tendsto ν g (𝓝 μ) →
         0 < (μ : Measure Ω) (low (μ : Measure Ω) p seq B k M cap) →
           Nonempty (Limit.Refinements (μ : Measure Ω) p S seq B cap)) :
    Limit.Realized p S cap a := by
  obtain ⟨g,ne,le,hr,law,t⟩ := obtain_limit ν freq
  have bound := ge_of_tendsto ((mass t hB).add (negligible.mono_left le))
    (hr.mp (keep.filter_mono le))
  rw [add_zero] at bound
  exact ⟨Ω,m,law,inferInstance,seq,B,hB.isOpen.measurableSet,bound,inc,top,data g le hr law t⟩

end MRChecks.Compact
#print axioms MRChecks.Compact.realize
