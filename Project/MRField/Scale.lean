import MRField.Lower
import MRField.Premium

/-!
# Uniform comparison at two cutoffs that differ by a constant
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Euler
open Finset Real
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {X : ℝ}

open Filter
variable {A c : ℝ}

theorem scaled_lower (q w : V → ℝ) (ha : 0 < A) (hc : 0 < c) (x : ℝ) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ X : ℝ in atTop, ∀ D : Finset V,
      Upper q w D A → (∀ v ∈ D, q v ≤ X^2) →
      (∀ y, x ≤ y → y ≤ X → c * y ≤ theta q w D y) →
      X * harmonic q w D ≤ U * (mass q w D X * log X) := by
  have hs : 0 < slope A := by unfold slope; positivity
  let L := 2 + 2 * slope A
  have hl : 0 < L := by unfold L; positivity
  let M := 4 * slope A * L
  let Z := fun X => exp (log (√X) / L)
  have ht : Tendsto Z atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_log_atTop.comp tendsto_sqrt_atTop).atTop_div_const hl)
  refine ⟨4 * exp M / c,by positivity,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (A / (c/2))),
    tendsto_sqrt_atTop.eventually (eventually_ge_atTop x),
    tendsto_sqrt_atTop.eventually (eventually_gt_atTop 1),eventually_ge_atTop 2]
    with X hz hcost hx hh hx' D u hD low
  have hX : 0 < X := by linarith
  have e : L * log (Z X) = log (√X) := by
    unfold Z
    rw [log_exp,mul_div_cancel₀ _ hl.ne']
  have lp := log_nonneg (one_lt_two.trans_le hz).le
  have htr : 2 * slope A * log (Z X) ≤ log (√X) := by
    rw [← e]
    exact mul_le_mul_of_nonneg_right (by unfold L; linarith) lp
  have hzh : Z X ^ 2 ≤ √X := by
    apply (log_le_log_iff (pow_pos (by linarith : 0 < Z X) 2)
      (sqrt_pos_of_pos hX)).mp
    rw [log_pow, ← e, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (by unfold L; linarith) lp
  have hsep : A * Z X ≤ c / 2 * √X := by
    calc
      _ ≤ (Z X * (c/2)) * Z X := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (half_pos hc)).mp hcost) (by linarith)
      _ = c / 2 * Z X ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hzh (half_pos hc).le
  have hm : slope A * log (X^2) ≤ M * log (Z X) := by
    unfold M
    rw [mul_assoc (4 * _),e,log_sqrt hX.le,log_pow,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  have h := u.lower hz hh hc (mul_self_sqrt hX.le) hsep (by nlinarith : 2 ≤ X^2) hD
    htr hm (fun y h => low y (hx.trans h))
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith

theorem compare (q a b g : V → ℝ) (ha : 0 < A) (hc : 0 < c) {M T K : ℝ}
    (hm : 0 ≤ M) (ht : 1 ≤ T) (hk : 0 < K) (x : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ D : Finset V,
      Upper q a D A → Upper q b D A → Upper q g D A →
      (∀ v ∈ D, q v ≤ T*X) →
      (∀ y, x ≤ y → y ≤ X → c * y ≤ theta q g D y) →
      (∀ v ∈ D, a v ≤ M) → (∀ v ∈ D, a v + g v ≤ b v) →
      K * mass q a D (T*X) ≤ mass q b D X := by
  obtain ⟨U,hu,lower⟩ := scaled_lower q b ha hc x
  let B := U * K * (A+1) * T
  obtain ⟨R,_,ratio'⟩ := ratio q a b g A hc hm x B
  filter_upwards [lower,eventually_ge_atTop R,eventually_ge_atTop T,eventually_gt_atTop 1]
    with X hlow hr htx hx D ua ub ug hD hl hM hg
  have hX := zero_lt_one.trans hx
  have h₁ := ratio' D ug (fun y h h' => hl y h (h'.trans hr)) ua.nonneg hM hg
  have h₂ := hlow D ub (fun v hv => (hD v hv).trans
    ((mul_le_mul_of_nonneg_right htx hX.le).trans_eq (sq X).symm)) (by
      intro y hy h
      apply (hl y hy h).trans
      apply sum_le_sum
      intro v hv
      have hd := (mem_below.mp hv).1
      have hv' := hg v hd
      have hₐ := ua.nonneg v hd
      exact mul_le_mul_of_nonneg_right (by linarith) (log_nonneg (ua.one v)))
  have hx' := le_mul_of_one_le_left hX.le ht
  have h₃ := (mul_le_mul_of_nonneg_left (log_le_log hX hx')
    (mass_nonneg ua.nonneg q _)).trans (ua.upper (hX.trans_le hx'))
  apply le_of_mul_le_mul_right _ (log_pos hx)
  apply le_of_mul_le_mul_left _ hu
  calc
    _ = U * K * (mass q a D (T*X) * log X) := by ring
    _ ≤ U * K * ((A+1) * (T*X) * harmonic q a D) :=
      mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = X * (B * harmonic q a D) := by unfold B; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₁ hX.le).trans h₂

end MRField.Euler
#print axioms MRField.Euler.compare
