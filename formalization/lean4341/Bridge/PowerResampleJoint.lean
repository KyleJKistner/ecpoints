import Bridge.PowerResample

/-!
# An independent reading with the same underlying marked sample

The second component is drawn uniformly. Tests of the original sample
keep exactly their old weight. The comparison with the old reading
allows a different test in every fibre of the retained data.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Resample
open Selmer.Support
open Selmer.Exposure (uniform)
open scoped Classical

variable {Ω L : Type*} [Fintype Ω] [Fintype L]
  (μ : Ω → ℚ) (read : Ω → L)

def atoms (z : L) : ℚ := mass μ (fun ω => read ω = z)

theorem regroup (P : L → Prop) : mass μ (P ∘ read) = mass (atoms μ read) P := by
  unfold atoms mass
  have pull (z : L) : (if P z then ∑ ω, if read ω = z then μ ω else 0 else 0) =
      ∑ ω, if read ω = z then if P z then μ ω else 0 else 0 := by
    by_cases h : P z <;> simp [h]
  simp_rw [pull]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp

theorem total_atoms : (∑ z, atoms μ read z) = ∑ ω, μ ω := by
  unfold atoms mass
  rw [Finset.sum_comm]
  simp

def product (L : Type*) [Fintype L] (μ : Ω → ℚ) (x : Ω × L) : ℚ :=
  μ x.1 / Fintype.card L

omit [Fintype Ω] in
theorem product_nonneg (h : ∀ ω, 0 ≤ μ ω) (x : Ω × L) :
    0 ≤ product L μ x := div_nonneg (h _) (Nat.cast_nonneg _)

theorem first [Nonempty L] (P : Ω → Prop) :
    mass (product L μ) (P ∘ Prod.fst) = mass μ P := by
  rw [mass,mass,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : P ω
  · simp only [Function.comp_apply,h,ite_true,product,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,← mul_div_assoc]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · simp [h]

theorem second (P : L → Prop) :
    mass (product L μ) (P ∘ Prod.snd) = mass (fun _ => uniform (atoms μ read)) P := by
  rw [mass,mass,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : P z
  · simp only [Function.comp_apply,h,ite_true,product,div_eq_mul_inv,← Finset.sum_mul,uniform,total_atoms]
  · simp [h]

theorem product_total [Nonempty L] :
    (∑ x, product L μ x) = ∑ ω, μ ω := by
  simpa [mass] using first (L := L) μ (fun _ => True)

theorem compare_rms {c δ : ℚ} (pos : 0 ≤ δ)
    (rms : ∑ z, (atoms μ read z - c)^2 ≤ (Fintype.card L : ℚ) * δ^2)
    (P : L → Prop) :
    |mass μ (P ∘ read) - mass (product L μ) (P ∘ Prod.snd)| ≤ Fintype.card L * δ / 2 := by
  rw [regroup,second μ read]
  exact cut_rms _ pos rms _

theorem compare {c δ : ℚ} (pos : 0 ≤ δ) (bound : ∀ z, |atoms μ read z - c| ≤ δ)
    (P : L → Prop) :
    |mass μ (P ∘ read) - mass (product L μ) (P ∘ Prod.snd)| ≤ Fintype.card L * δ / 2 := by
  rw [regroup,second μ read]
  exact cut _ pos bound _

end ECPoints.Resample

#print axioms ECPoints.Resample.first
#print axioms ECPoints.Resample.compare_rms
#print axioms ECPoints.Resample.compare
