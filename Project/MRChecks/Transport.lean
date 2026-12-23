import MRChecks.Conclusion
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Transporting conditional success under relabeling

The source and target are the same probability space with possibly different
sub-sigma fields. The inverse map carries the source sub-sigma field into
the target one. Sets fixed by a relabeling need only be fixed almost surely.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Transport
open MeasureTheory Filter Set MRChecks.Support MRChecks.Conclusion
open scoped MeasureTheory

variable {Ω : Type} {m m' n n' : MeasurableSpace Ω} [amb : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ : Ω ≃ᵐ Ω) (pres : MeasurePreserving ρ μ μ)
    {B B' : Set Ω}

structure Match (m m' : MeasurableSpace Ω) : Prop where
  target : m ≤ amb
  source : m' ≤ amb
  forward : Measurable[m',m] ρ
  reverse : Measurable[m,m'] (@MeasurableEquiv.symm Ω Ω amb amb ρ)

include pres in
theorem conditional (M : Match ρ m m') (hB : MeasurableSet[amb] B) (hB' : MeasurableSet[amb] B')
    (he : ρ ⁻¹' B =ᵐ[μ] B') :
    (cp μ m B) ∘ ρ =ᵐ[μ] cp μ m' B' := by
  have int : Integrable (cp μ m B) μ := integrable_condExp
  have hs : Measurable[m'] (cp μ m B ∘ ρ) := (cp_meas μ _ _).comp M.forward
  let f := B.indicator (fun _ => (1:ℝ))
  let f' := B'.indicator (fun _ => (1:ℝ))
  have ef : f ∘ ρ =ᵐ[μ] f' := by
    filter_upwards [he] with x hx
    change (ρ x ∈ B) = (x ∈ B') at hx
    by_cases hv : x ∈ B'
    · have : ρ x ∈ B := hx.symm ▸ hv
      simp [f,f',this,hv]
    · have : ρ x ∉ B := hx.symm ▸ hv
      simp [f,f',this,hv]
  apply ae_eq_condExp_of_forall_setIntegral_eq M.source
    ((integrable_const (μ := μ) (1 : ℝ)).indicator hB')
    (fun _ _ _ => (pres.integrable_comp_of_integrable int).integrableOn)
  · intro s h _
    have im : MeasurableSet[m] (ρ '' s) := by
      rw [ρ.image_eq_preimage_symm]
      exact M.reverse h
    change (∫ x in s, cp μ m B (ρ x) ∂μ) = ∫ x in s, f' x ∂μ
    rw [← pres.setIntegral_image_emb ρ.measurableEmbedding (cp μ m B),
      integral_congr_ae (ae_restrict_of_ae ef.symm)]
    change (∫ x in ρ '' s, cp μ m B x ∂μ) = ∫ x in s, f (ρ x) ∂μ
    rw [← pres.setIntegral_image_emb ρ.measurableEmbedding f]
    exact setIntegral_condExp M.target ((integrable_const _).indicator hB) im
  · exact hs.stronglyMeasurable.aestronglyMeasurable

include pres in
theorem step (p : ℝ) (M : Match ρ m m') (N : Match ρ n n')
    (hB : MeasurableSet[amb] B) (hB' : MeasurableSet[amb] B') (he : ρ ⁻¹' B =ᵐ[μ] B') :
    ρ ⁻¹' wins μ p m n B =ᵐ[μ] wins μ p m' n' B' := by
  have e : ρ ⁻¹' hull μ n B =ᵐ[μ] hull μ n' B' := by
    filter_upwards [conditional μ ρ pres N hB hB' he] with x hx
    exact congrArg (fun t : ℝ => 0 < t) hx
  filter_upwards [conditional μ ρ pres M (N.target _ (hull_meas μ n B))
    (N.source _ (hull_meas μ n' B')) e] with x hx
  exact congrArg (fun t : ℝ => t ≤ 1/p) hx

variable {W : Type} [Fintype W] (p : ℝ) (s t : W → ℕ → MeasurableSpace Ω)

include pres in
theorem small (hB : MeasurableSet[amb] B) (hB' : MeasurableSet[amb] B') (he : ρ ⁻¹' B =ᵐ[μ] B')
    (matchSeq : ∀ w i, Match ρ (s w i) (t w i)) (k M C : ℕ) :
    ρ ⁻¹' low μ p s B k M C =ᵐ[μ] low μ p t B' k M C := by
  have e : ∀ᵐ x ∂μ, ∀ w i, (ρ x ∈ wins μ p (s w i) (s w (i+1)) B) =
      (x ∈ wins μ p (t w i) (t w (i+1)) B') :=
    ae_all_iff.mpr fun w => ae_all_iff.mpr fun i =>
      step μ ρ pres p (matchSeq w i) (matchSeq w (i+1)) hB hB' he
  filter_upwards [e,he] with x hx hb
  change (ρ x ∈ B) = (x ∈ B') at hb
  have h : tally μ p s B k (ρ x) = tally μ p t B' k x := by
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hv : x ∈ event μ p t B' w j
    · have : ρ x ∈ event μ p s B w j := by simpa [event,hx,hb] using hv
      simp [hv,this]
    · have : ρ x ∉ event μ p s B w j := by simpa [event,hx,hb] using hv
      simp [hv,this]
  exact congrArg₂ And hb (congrArg (fun y => y < (Fintype.card W : ℝ)*(M-(C:ℝ))) h)

omit [IsProbabilityMeasure μ] in
theorem measurable (top : ∀ w i, s w i ≤ amb) (hB : MeasurableSet[amb] B) (k M C : ℕ) :
    MeasurableSet[amb] (low μ p s B k M C) := by
  have mt : Measurable (tally μ p s B k) := by
    refine Finset.measurable_fun_sum _ (fun w _ => Finset.measurable_fun_sum _ ?_)
    intro j _
    exact measurable_const.indicator (hB.inter (top w j _ (wins_meas μ _ _ _ _)))
  exact hB.inter (measurableSet_lt mt measurable_const)

end MRChecks.Transport
#print axioms MRChecks.Transport.small
