import MRField.Release.ScoutAdic

/-! Surjectivity of the comparison between the two completions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace QACorner
open OAI.NumberTheory.Transcendence.Arith NumberField IsDedekindDomain Function
open MRScout.Adic
variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)
local notation "E" => HeightOneSpectrum.adicCompletion K v
local notation "B" => Place.Completion (Place.fin v)

theorem continuous_bridge : UniformContinuous (bridge v) :=
  uniformContinuous_uniformly_extend (inducing v) (dense v) (uniform v)

theorem norm_bridge (x : E) : ‖bridge v x‖ ^ v.deg = ‖x‖ := by
  refine (dense v).induction_on x
    (isClosed_eq (((continuous_bridge v).continuous.norm).pow _) continuous_norm) ?_
  intro y
  change ‖bridge v (algebraMap K E y.ofAbs)‖ ^ v.deg = ‖source v y‖
  rw [bridge_base,norm_source]
  exact norm_dest v y

theorem inducing_bridge : IsUniformInducing (bridge v) := by
  refine Metric.isUniformInducing_iff.mpr ⟨continuous_bridge v,fun δ hδ =>
    ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩⟩
  intro x y h
  rw [dist_eq_norm,← map_sub] at h
  rw [dist_eq_norm,← norm_bridge]
  exact (pow_le_of_le_one (norm_nonneg _) (lt_min_iff.mp h).2.le v.deg_pos.ne').trans_lt
    (lt_min_iff.mp h).1

theorem onto_bridge : Surjective (bridge v) := by
  intro y
  exact (Place.fin v).denseRange_algebraMap.induction_on
    (p := fun z => z ∈ Set.range (bridge v)) y (inducing_bridge v).isComplete_range.isClosed
    (fun x => ⟨algebraMap K E x,bridge_base v x⟩)

end QACorner
#print axioms QACorner.norm_bridge
#print axioms QACorner.onto_bridge
