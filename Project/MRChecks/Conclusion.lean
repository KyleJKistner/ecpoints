import MRChecks.Support
import MRChecks.Scales

/-!
# Final probability bound from a selection statement

Use any finite nonempty set W of orders. The selection hypothesis in
"criterion" is where the arithmetic and exchangeability arguments enter.
It is required only on one particular low-count event.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Conclusion

open MeasureTheory Filter MRChecks.Support
open scoped MeasureTheory

variable {Ω W : Type} [Fintype W] {m₀ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℝ) (seq : W → ℕ → MeasurableSpace Ω)
    (B : Set Ω) (k : ℕ)

def event (w : W) (j : ℕ) := B ∩ wins μ p (seq w j) (seq w (j+1)) B

def tally (x : Ω) : ℝ :=
  ∑ w : W, ∑ j ∈ Finset.range k, (event μ p seq B w j).indicator (1 : Ω → ℝ) x

def count (x : Ω) (w : W) (j : ℕ) : ℕ :=
  (event μ p seq B w j).indicator (1 : Ω → ℕ) x

omit [IsProbabilityMeasure μ] in
theorem cast_count (x : Ω) :
    ((∑ w : W, ∑ j ∈ Finset.range k, count μ p seq B x w j : ℕ) : ℝ) =
      tally μ p seq B k x := by
  unfold tally count
  simp only [Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : x ∈ event μ p seq B w j <;> simp [h]

theorem bound (hp : 1 < p) (hB : MeasurableSet[m₀] B)
    (h : ∀ w i, i < k → seq w i ≤ seq w (i+1))
    (hr : ∀ w i, i ≤ k → seq w i ≤ m₀) :
    Integrable (tally μ p seq B k) μ ∧
    ∫ x, tally μ p seq B k x ∂μ ≤ (Fintype.card W : ℝ) * (1/(p-1)) := by
  let f := fun (w : W) (i : ℕ) => (event μ p seq B w i).indicator (1 : Ω → ℝ)
  have meas (w : W) (i : ℕ) (hi : i ∈ Finset.range k) :
      MeasurableSet[m₀] (event μ p seq B w i) :=
    hB.inter (hr w i (Finset.mem_range.mp hi).le _ (wins_meas μ p _ _ B))
  have hi (w : W) (i : ℕ) (h' : i ∈ Finset.range k) : Integrable (f w i) μ :=
    (integrable_const (μ := μ) (1 : ℝ)).indicator (meas w i h')
  have hw (w : W) : Integrable (fun x => ∑ i ∈ Finset.range k, f w i x) μ :=
    integrable_finsetSum _ (hi w)
  constructor
  · exact integrable_finsetSum _ fun w _ => hw w
  · unfold tally
    rw [integral_finsetSum _ (fun w _ => hw w)]
    have per (w : W) : ∫ x, ∑ i ∈ Finset.range k, f w i x ∂μ ≤ 1/(p-1) := by
      rw [integral_finsetSum _ (hi w)]
      refine le_trans ?_ (budget μ hp (seq w) k (h w) (hr w) hB)
      exact Finset.sum_le_sum fun i hi' => (integral_indicator_one (μ := μ) (meas w i hi')).le
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun w _ => per w)

def low (M C : ℕ) : Set Ω :=
  B ∩ {x | tally μ p seq B k x < (Fintype.card W : ℝ) * (M - (C : ℝ))}

variable [Nonempty W]

theorem positive_low (hp : 1 < p) (hB : MeasurableSet[m₀] B)
    (h : ∀ w i, i < k → seq w i ≤ seq w (i+1))
    (hr : ∀ w i, i ≤ k → seq w i ≤ m₀) (M C : ℕ)
    (tooLarge : 1/(p-1) < μ.real B * (M - (C : ℝ))) :
    0 < μ (low μ p seq B k M C) := by
  by_contra! hsmall
  have hx : ∀ᵐ x ∂μ, x ∉ low μ p seq B k M C := by
    rw [ae_iff]
    simpa using (nonpos_iff_eq_zero.mp hsmall)
  obtain ⟨hin,hup⟩ := bound μ p seq B k hp hB h hr
  let u := (Fintype.card W : ℝ) * (M - (C : ℝ))
  have hle : B.indicator (fun _ : Ω => u) ≤ᵐ[μ] tally μ p seq B k := by
    filter_upwards [hx] with x hx'
    by_cases hb : x ∈ B
    · rw [Set.indicator_of_mem hb]
      exact le_of_not_gt (fun hz => hx' ⟨hb,hz⟩)
    · rw [Set.indicator_of_notMem hb, ← cast_count]
      exact Nat.cast_nonneg _
  have hi := integral_mono_ae ((integrable_const (μ := μ) u).indicator hB) hin hle
  rw [integral_indicator hB,setIntegral_const,smul_eq_mul] at hi
  have hc : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  unfold u at hi
  rw [mul_left_comm] at hi
  exact (not_lt_of_ge (hi.trans hup)) (mul_lt_mul_of_pos_left tooLarge hc)



/-- Data required on a selected vertex. A and D are scores on the two
blocks and P and Q are scores on the larger prefix. The last condition
asks for one successful step at each scale with unchanged scores. -/
def Selected (M C : ℕ) (x : Ω) : Prop :=
  ∃ (A D P Q : ℕ → W → ℕ) (swap : ℕ → W ≃ W) (place : W → ℕ → ℕ),
    (∀ i < M, ∀ w, A i w ≤ P i w) ∧ (∀ i < M, ∀ w, D i w ≤ Q i w) ∧
    (∀ i, i+1 < M → ∀ w, P i w ≤ A (i+1) w) ∧
    (∀ i, i+1 < M → ∀ w, Q i w ≤ D (i+1) (swap i w)) ∧
    (∀ i < M, ∀ w, P i w + Q i w ≤ C) ∧
    (∀ w, Set.InjOn (place w) ↑(Finset.range M)) ∧ (∀ w i, i < M → place w i < k) ∧
    (∀ w i, i < M → A i w = P i w → D i w = Q i w →
      x ∈ wins μ p (seq w (place w i)) (seq w (place w i + 1)) B)

/-- The arithmetic input is isolated in the selection hypothesis. -/
theorem criterion (hp : 1 < p) (hB : MeasurableSet[m₀] B)
    (h : ∀ w i, i < k → seq w i ≤ seq w (i+1))
    (hr : ∀ w i, i ≤ k → seq w i ≤ m₀) (M C : ℕ)
    (select : 0 < μ (low μ p seq B k M C) →
      ∃ x ∈ low μ p seq B k M C, Selected μ p seq B k M C x) :
    μ.real B * (M - (C : ℝ)) ≤ 1/(p-1) := by
  by_contra! hlarge
  obtain ⟨x,⟨hb,hl⟩,A,D,P,Q,swap,place,ha,hd,hp',hq',cap,hinj,ht,hw⟩ :=
    select (positive_low μ p seq B k hp hB h hr M C hlarge)
  have step (w : W) (i : ℕ) (hi : i < M) (a : A i w = P i w) (d : D i w = Q i w) :
      1 ≤ count μ p seq B x w (place w i) := by
    have he : x ∈ event μ p seq B w (place w i) := ⟨hb,hw w i hi a d⟩
    simp [count,he]
  have bound' := Scales.many A D P Q M C k (count μ p seq B x) place ha hd hp' swap hq'
    cap step hinj ht
  have le : (Fintype.card W : ℝ) * M ≤ (Fintype.card W : ℝ) * C + tally μ p seq B k x := by
    rw [← cast_count]
    exact_mod_cast bound'
  change tally μ p seq B k x < (Fintype.card W : ℝ) * (M - (C : ℝ)) at hl
  rw [mul_sub] at hl
  linarith

end MRChecks.Conclusion
#print axioms MRChecks.Conclusion.criterion
