import MRField.Disintegrate
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-!
# Uniform probability on finite products
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Sampling.Uniform
open Finset Function
open scoped Classical BigOperators
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  {Ω : Type} [Fintype Ω] {V : Type}


theorem prob_nonneg (P : Ω → Prop) : 0 ≤ prob P := by
  rw [uniform]
  positivity

theorem prob_mono {P Q : Ω → Prop} (h : ∀ w, P w → Q w) : prob P ≤ prob Q := by
  unfold prob
  apply expect_le_expect
  intro w _
  by_cases hw : P w
  · simp [hw,h w hw]
  simp only [ite_eq_right hw]
  split <;> simp

theorem prob_equiv {D : Type} [Fintype D] (e : D ≃ Ω) (P : Ω → Prop) :
    prob (P ∘ e) = prob P :=
  Fintype.expect_equiv e _ _ fun _ => rfl

theorem prob_resample (i : I) [Nonempty (X i)] (P : (∀ j, X j) → Prop) :
    prob P = 𝔼 z, prob (fun y => P (update z i y)) := by
  unfold prob
  exact resample i _

theorem prob_coord [∀ i, Nonempty (X i)] (i : I) (P : X i → Prop) :
    prob (fun z : ∀ j, X j => P (z i)) = prob P :=
  marginal i (fun y => if P y then 1 else 0)

theorem prob_power (l : ℕ) (P : Ω → Prop) :
    prob (fun z : Fin l → Ω => ∀ i, P (z i)) = prob P ^ l := by
  let e : {z : Fin l → Ω // ∀ i, P (z i)} ≃ (Fin l → {w : Ω // P w}) :=
    ⟨fun z i => ⟨z.val i,z.prop i⟩,fun z => ⟨fun i => (z i).val,fun i => (z i).prop⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [uniform,uniform,Nat.card_congr e,Nat.card_fun,Nat.card_fin,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,div_pow]

theorem expect_power [Nonempty Ω] (l : ℕ) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (𝔼 x, f x)^l ≤ 𝔼 x, f x ^ l := by
  let c : ℝ := (Fintype.card Ω : ℝ)⁻¹
  have hc : (∑ _ : Ω, c) = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hc' : 0 ≤ c := by unfold c; positivity
  have h := (convexOn_pow (𝕜 := ℝ) l).map_sum_le (fun _ _ => hc') hc
    (show ∀ x ∈ (univ : Finset Ω), f x ∈ Set.Ici (0:ℝ) from fun x _ => hf x)
  simp only [smul_eq_mul,← mul_sum] at h
  simpa only [Fintype.expect_eq_sum_div_card,c,inv_mul_eq_div] using h

theorem Dense.prob_lt {P : Ω → Prop} {ε : ℝ} (h : Dense ε P) (he : 0 ≤ ε) :
    ε < prob P := by
  obtain ⟨w,_⟩ := h.nonempty he
  have : Nonempty Ω := ⟨w⟩
  rw [uniform,lt_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  rw [Dense,Nat.card_eq_fintype_card (α := Ω)] at h
  exact h

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.expect_power
