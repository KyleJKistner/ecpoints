import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-!
# Conditional supports and the probability budget

These arguments work on an arbitrary probability space. No independence
or finite-alphabet assumption is made here.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Support

open MeasureTheory Set Filter
open scoped MeasureTheory ENNReal

variable {Ω : Type} {m₀ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {m n : MeasurableSpace Ω} {B A : Set Ω}

def cp (m : MeasurableSpace Ω) (B : Set Ω) : Ω → ℝ :=
  μ[B.indicator (fun _ => (1 : ℝ)) | m]

def hull (m : MeasurableSpace Ω) (B : Set Ω) := {x | 0 < cp μ m B x}

def wins (p : ℝ) (m n : MeasurableSpace Ω) (B : Set Ω) :=
  {x | cp μ m (hull μ n B) x ≤ 1 / p}

omit [IsProbabilityMeasure μ] in
theorem cp_meas (m : MeasurableSpace Ω) (B : Set Ω) : Measurable[m] (cp μ m B) :=
  stronglyMeasurable_condExp.measurable

omit [IsProbabilityMeasure μ] in
theorem hull_meas (m : MeasurableSpace Ω) (B : Set Ω) : MeasurableSet[m] (hull μ m B) :=
  measurableSet_lt measurable_const (cp_meas μ m B)

omit [IsProbabilityMeasure μ] in
theorem wins_meas (p : ℝ) (m n : MeasurableSpace Ω) (B : Set Ω) :
    MeasurableSet[m] (wins μ p m n B) :=
  measurableSet_le (cp_meas μ m _) measurable_const

omit [IsProbabilityMeasure μ] in
theorem cp_nonneg (m : MeasurableSpace Ω) (B : Set Ω) : 0 ≤ᵐ[μ] cp μ m B := by
  apply condExp_nonneg
  filter_upwards with x
  exact indicator_nonneg (fun _ _ => zero_le_one) x

theorem cp_integral (hm : m ≤ m₀) (hA : MeasurableSet[m] A) (hB : MeasurableSet[m₀] B) :
    ∫ x in A, cp μ m B x ∂μ = μ.real (A ∩ B) := by
  unfold cp
  rw [setIntegral_condExp hm ((integrable_const (μ := μ) (1 : ℝ)).indicator hB) hA,
      setIntegral_indicator hB, setIntegral_const]
  simp

theorem covered (hm : m ≤ m₀) (hB : MeasurableSet[m₀] B) :
    B ≤ᵐ[μ] hull μ m B := by
  have hs := (hull_meas μ m B).compl
  have hz : μ.real ((hull μ m B)ᶜ ∩ B) ≤ 0 := by
    rw [← cp_integral μ hm hs hB]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem (hm _ hs)] with x hx
    exact not_lt.mp hx
  rw [ae_le_set, ← measureReal_eq_zero_iff]
  rw [Set.sdiff_eq,inter_comm]
  exact le_antisymm hz measureReal_nonneg

theorem minimal (hm : m ≤ m₀) (hB : MeasurableSet[m₀] B) (hA : MeasurableSet[m] A)
    (h : B ≤ᵐ[μ] A) : hull μ m B ≤ᵐ[μ] A := by
  have hz : ∫ x in Aᶜ, cp μ m B x ∂μ = 0 := by
    rw [cp_integral μ hm hA.compl hB, inter_comm, ← Set.sdiff_eq,
      measureReal_eq_zero_iff]
    exact ae_le_set.mp h
  have he : cp μ m B =ᵐ[μ.restrict Aᶜ] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae (cp_nonneg μ m B))
      (show Integrable (cp μ m B) μ from integrable_condExp).integrableOn).mp hz
  filter_upwards [(ae_restrict_iff' (hm _ hA.compl)).mp he] with x hx
  intro hh
  by_contra hn
  exact ne_of_gt (show 0 < cp μ m B x from hh) (hx hn)

theorem nested (hn : n ≤ m₀) (hmn : m ≤ n) (hB : MeasurableSet[m₀] B) :
    hull μ n B ≤ᵐ[μ] hull μ m B :=
  minimal μ hn hB (hmn _ (hull_meas μ m B)) (covered μ (hmn.trans hn) hB)


theorem cp_mono_on {C : Set Ω} (hm : m ≤ m₀) (hc : MeasurableSet[m] C)
    (ha : MeasurableSet[m₀] A) (hb : MeasurableSet[m₀] B) (h : C ∩ A ≤ᵐ[μ] B) :
    ∀ᵐ x ∂μ, x ∈ C → cp μ m A x ≤ cp μ m B x := by
  let f : Ω → ℝ := fun _ => 1
  have ia : Integrable (A.indicator f) μ := (integrable_const (μ := μ) (1 : ℝ)).indicator ha
  have ib : Integrable (B.indicator f) μ := (integrable_const (μ := μ) (1 : ℝ)).indicator hb
  have le : C.indicator (A.indicator f) ≤ᵐ[μ] C.indicator (B.indicator f) := by
    filter_upwards [h] with x hx
    by_cases e : x ∈ C
    · rw [indicator_of_mem e,indicator_of_mem e]
      by_cases a : x ∈ A
      · have b : x ∈ B := hx ⟨e,a⟩
        rw [indicator_of_mem a,indicator_of_mem b]
      · rw [indicator_of_notMem a]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
    · simp [e]
  have s := condExp_mono (m := m) (ia.indicator (hm C hc)) (ib.indicator (hm C hc)) le
  filter_upwards [s, condExp_indicator (m := m) ia hc, condExp_indicator (m := m) ib hc]
    with x hx h₁ h₂ xc
  rw [h₁,h₂,indicator_of_mem xc,indicator_of_mem xc] at hx
  exact hx

/-- If the event at the corner forces a test of the larger sigma field,
and that test has conditional probability at most 1/p on the old event,
the conditional support drops there. -/
theorem witness {C F : Set Ω} {p : ℝ} (hn : n ≤ m₀) (hmn : m ≤ n)
    (hB : MeasurableSet[m₀] B) (hc : MeasurableSet[m] C) (hf : MeasurableSet[n] F)
    (obstruction : C ∩ B ≤ᵐ[μ] F)
    (uniform : ∀ᵐ x ∂μ, x ∈ C → cp μ m F x ≤ 1 / p) :
    C ≤ᵐ[μ] wins μ p m n B := by
  have h : B ≤ᵐ[μ] Cᶜ ∪ F := by
    filter_upwards [obstruction] with x hx xb
    by_cases h' : x ∈ C
    · exact Or.inr (hx ⟨h',xb⟩)
    · exact Or.inl h'
  have h' := minimal μ hn hB ((hmn C hc).compl.union hf) h
  have h'' : C ∩ hull μ n B ≤ᵐ[μ] F := by
    filter_upwards [h'] with x hx ⟨xc,xb⟩
    exact Or.resolve_left (hx xb) (not_not.mpr xc)
  have c := cp_mono_on μ (hmn.trans hn) hc (hn _ (hull_meas μ n B)) (hn _ hf) h''
  filter_upwards [c,uniform] with x hx hu xc
  exact (hx xc).trans (hu xc)

theorem real_mono (h : A ≤ᵐ[μ] B) : μ.real A ≤ μ.real B :=
  ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae h)

theorem success_cost {p : ℝ} (hp : 1 < p) (hn : n ≤ m₀) (hmn : m ≤ n)
    (hB : MeasurableSet[m₀] B) :
    (p-1) * μ.real (B ∩ wins μ p m n B) ≤ μ.real (hull μ m B) - μ.real (hull μ n B) := by
  let S := hull μ m B
  let T := hull μ n B
  let W := wins μ p m n B
  let a := S ∩ W
  have hm := hmn.trans hn
  have ha : MeasurableSet[m] a := (hull_meas μ m B).inter (wins_meas μ p m n B)
  have ht : MeasurableSet[m₀] T := hn _ (hull_meas μ n B)
  have hct : μ.real (a ∩ T) ≤ μ.real a / p := by
    rw [← cp_integral μ hm ha ht]
    have i : Integrable (cp μ m T) μ := integrable_condExp
    have j : Integrable (fun _ : Ω => 1 / p) μ := integrable_const (μ := μ) _
    have h := setIntegral_mono_on i.integrableOn j.integrableOn (hm a ha)
      (fun _ hx => (show cp μ m T _ ≤ 1 / p from hx.2))
    rw [setIntegral_const, smul_eq_mul, ← mul_div_assoc,mul_one] at h
    exact h
  have inc : μ.real (B ∩ W) ≤ μ.real (a ∩ T) := by
    apply real_mono
    filter_upwards [covered μ hm hB,covered μ hn hB] with x hs ht' ⟨xb,xw⟩
    exact ⟨⟨hs xb,xw⟩,ht' xb⟩
  have sub : μ.real (a \ T) ≤ μ.real (S \ T) :=
    measureReal_mono (Set.sdiff_subset_sdiff_left (inter_subset_left : a ⊆ S))
  have hs : μ.real (S ∩ T) = μ.real T := by
    apply measureReal_congr
    filter_upwards [nested μ hn hmn hB] with x hx
    exact propext ⟨fun h => h.2, fun h => ⟨hx h,h⟩⟩
  have ha' := measureReal_inter_add_sdiff (μ := μ) (s := a) ht
  have hs' := measureReal_inter_add_sdiff (μ := μ) (s := S) ht
  rw [hs] at hs'
  have p0 : 0 < p := zero_lt_one.trans hp
  have pd := (le_div_iff₀ p0).mp hct
  refine (mul_le_mul_of_nonneg_left inc (sub_nonneg.mpr hp.le)).trans ?_
  change (p-1) * μ.real (a ∩ T) ≤ μ.real S - μ.real T
  linarith

/-- The sum of the probabilities of winning *and* lying in the original
event is bounded uniformly in the length of the chain. -/
theorem budget {p : ℝ} (hp : 1 < p) (mseq : ℕ → MeasurableSpace Ω)
    (k : ℕ) (h : ∀ i < k, mseq i ≤ mseq (i+1)) (hk : ∀ i ≤ k, mseq i ≤ m₀)
    (hB : MeasurableSet[m₀] B) :
    ∑ i ∈ Finset.range k, μ.real (B ∩ wins μ p (mseq i) (mseq (i+1)) B) ≤ 1 / (p-1) := by
  rw [le_div_iff₀ (sub_pos.mpr hp),mul_comm,Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.range k) (fun i hi =>
    success_cost μ hp (hk (i+1) (Finset.mem_range.mp hi)) (h i (Finset.mem_range.mp hi)) hB)).trans ?_
  rw [Finset.sum_range_sub' (fun i => μ.real (hull μ (mseq i) B))]
  exact (sub_le_self _ measureReal_nonneg).trans measureReal_le_one

end MRChecks.Support
#print axioms MRChecks.Support.witness
#print axioms MRChecks.Support.budget
