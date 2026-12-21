import Bridge.DiscPlaces

/-!
# Local contributions from distances of integral embeddings

An exponent a in the integral distance estimate gives a times
(degree minus one) powers of the prime in the discriminant.
Use OpenAI's attained separation and logarithmic determinant formula.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace ECPoints.Discriminant
open OAI.NumberTheory.RankCircuits.XL North
open NumberField Module
open scoped Classical
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness
open Real

def Close (K : Type) [Field K] [NumberField K] (q : Nat.Primes) (a : ℕ) : Prop :=
  ∀ (v w : FinEmb K q) (x : 𝓞 K), ‖v x - w x‖ ^ finrank ℚ K ≤ ((q.val : ℝ)⁻¹) ^ a

namespace Close
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
variable {q : Nat.Primes} {a : ℕ} (h : Close K q a)

include h in
theorem transport (e : K ≃ₐ[ℚ] L) : Close L q a := by
  intro v w x
  let y := RingOfIntegers.mapRingEquiv e.symm.toRingEquiv x
  have hy : e y = x := e.apply_symm_apply _
  have hv := h (v.comp e.toRingEquiv.toRingHom) (w.comp e.toRingEquiv.toRingHom) y
  change ‖v (e y) - w (e y)‖ ^ finrank ℚ K ≤ _ at hv
  rwa [hy, e.toLinearEquiv.finrank_eq] at hv

variable {F : Amb} [NumberField F]
theorem contact (hf : Close F q a) {v w : FinEmb F q} (hne : v ≠ w) :
    a * log q.val ≤ finrank ℚ F * padContact v w := by
  obtain ⟨x,hx⟩ := Ram.sep_attained v w
  have he := hf v w x
  rw [hx] at he
  have hl := log_le_log (pow_pos (Ram.sep_pos hne) _) he
  rw [log_pow, log_pow, log_inv] at hl
  rw [Ram.contact_eq]
  simp only [mul_neg] at hl ⊢
  simpa only [neg_neg] using neg_le_neg hl

theorem different (hf : Close F q a) (v : FinEmb F q) :
    ((finrank ℚ F - 1 : ℕ) : ℝ) * (a * log q.val) ≤
      finrank ℚ F * localDiffAt v := by
  rw [localDiffAt, finsum_eq_sum_of_fintype,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ v), Ram.contact_self,
    zero_add, Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum (fun w hw => contact hf (Finset.ne_of_mem_erase hw).symm))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Embeddings.card]

theorem total (hf : Close F q a) :
    (((finrank ℚ F - 1) * a : ℕ) : ℝ) * log q.val ≤ -log ‖(discr F : Cp q)‖ := by
  rw [Nat.cast_mul, mul_assoc, Ram.discr_sum]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (finrank_pos (R := ℚ) (M := F)) :
    (0 : ℝ) < finrank ℚ F)
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum fun v _ => different hf v)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Embeddings.card]

theorem int_dvd (hf : Close F q a) :
    (q.val : ℤ) ^ ((finrank ℚ F - 1) * a) ∣ discr F := by
  let n := (finrank ℚ F - 1) * a
  have hq : (0 : ℝ) < q.val := Nat.cast_pos.mpr q.property.pos
  rw [← Padic.norm_int_le_pow_iff_dvd, ← cp_norm_int, zpow_neg, zpow_natCast]
  have hp : 0 < ‖(discr F : Cp q)‖ :=
    norm_pos_iff.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  rw [← log_le_log_iff hp (inv_pos.mpr (pow_pos hq n)), log_inv, log_pow]
  simpa only [neg_neg] using neg_le_neg (total hf)

include h in
theorem dvd : q.val ^ ((finrank ℚ K - 1) * a) ∣ (discr K).natAbs := by
  let σ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e : K ≃ₐ[ℚ] σ.fieldRange := σ.equivFieldRange
  let _ : FiniteDimensional ℚ σ.fieldRange := e.toLinearEquiv.finiteDimensional
  let _ : NumberField σ.fieldRange := NumberField.of_module_finite ℚ _
  have hi := int_dvd (h.transport e)
  rw [← e.toLinearEquiv.finrank_eq, ← discr_eq_discr_of_algEquiv K e] at hi
  simpa only [Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hi

end Close
end ECPoints.Discriminant

#print axioms ECPoints.Discriminant.Close.dvd
