import Bridge.HaarFiniteLaw
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Finite Fourier inversion for the profile-dependent matrix law

Bounds on the nontrivial characters, each tested on arbitrary retained
profiles, control the joint test in the original sample. The contribution
of the trivial character cancels separately on every selected profile set.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

namespace ECPoints.Conductor.HaarFinite

open ECPoints.Statement
open scoped Classical

variable {α β T : Type*} [AddCommGroup T] [Fintype T]

/-- Nontrivial complex characters of the finite additive matrix group. -/
def nontrivialChars (T : Type*) [AddCommGroup T] [Fintype T] : Finset (AddChar T ℂ) :=
  Finset.univ.erase 0

@[simp] theorem mem_nontrivialChars {ψ : AddChar T ℂ} :
    ψ ∈ nontrivialChars T ↔ ψ ≠ 0 := by
  simp [nontrivialChars]

/-- Average character value, gated by the dimension and a retained profile set. -/
def charBias (S : Set α) (keep : α → Prop) (profile : α → β) (K : Kernel α T)
    (ψ : AddChar T ℂ) (P : β → Prop) : ℂ :=
  (∑' x : S, if keep x.1 ∧ P (profile x.1)
    then ∑ t, (K.weight x.1 t : ℂ) * ψ t else 0) / (Nat.card S : ℂ)

/-- Orthogonality with the zero frequency removed for a single row of a kernel. -/
theorem row_inversion (w : T → ℝ) (hw : ∑ t, w t = 1) (t : T) :
    (∑ ψ ∈ nontrivialChars T, (∑ u, (w u : ℂ) * ψ u) * ψ (-t)) =
      ((w t - (Nat.card T : ℝ)⁻¹ : ℝ) : ℂ) * (Fintype.card T : ℂ) := by
  have full : (∑ ψ : AddChar T ℂ, (∑ u, (w u : ℂ) * ψ u) * ψ (-t)) =
      (w t : ℂ) * (Fintype.card T : ℂ) := by
    simp_rw [Finset.sum_mul, mul_assoc, ← AddChar.map_add_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite, ← sub_eq_add_neg, sub_eq_zero]
    simp
  rw [nontrivialChars, Finset.sum_erase_eq_sub (Finset.mem_univ _), full]
  have hc : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [AddChar.zero_apply, mul_one, ← Complex.ofReal_sum, hw, Complex.ofReal_one,
    Nat.card_eq_fintype_card, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_natCast,
    sub_mul, inv_mul_cancel₀ hc]

theorem atom_inversion {S : Set α} (hS : S.Finite) (keep : α → Prop)
    (profile : α → β) (K : Kernel α T) (t : T) (P : β → Prop) :
    (∑ ψ ∈ nontrivialChars T, charBias S keep profile K ψ P * ψ (-t)) =
      (atomError S keep profile K t P : ℂ) * (Fintype.card T : ℂ) := by
  let := hS.fintype
  simp only [charBias, atomError, uniformExpect, tsum_fintype, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_sum, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : keep x.1 ∧ P (profile x.1)
  · simp only [h]
    exact row_inversion (K.weight x.1) (K.total x.1) t
  · simp [h]

theorem atomError_le_of_charBias {S : Set α} (hS : S.Finite) {keep : α → Prop}
    {profile : α → β} {K : Kernel α T} (t : T) (P : β → Prop)
    (δ : AddChar T ℂ → ℝ)
    (hδ : ∀ ψ : AddChar T ℂ, ψ ≠ 0 → ‖charBias S keep profile K ψ P‖ ≤ δ ψ) :
    |atomError S keep profile K t P| ≤
      (∑ ψ ∈ nontrivialChars T, δ ψ) / (Fintype.card T : ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  have h := norm_sum_le (nontrivialChars T)
    (fun ψ => charBias S keep profile K ψ P * ψ (-t))
  rw [atom_inversion hS keep profile K t P, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast] at h
  refine h.trans (Finset.sum_le_sum fun ψ hψ => ?_)
  rw [norm_mul, ψ.norm_apply, mul_one]
  exact hδ ψ (mem_nontrivialChars.mp hψ)

/-- The arithmetic input in terms of nontrivial characters only. -/
def FourierEstimate (S : Set α) (keep : α → Prop) (profile : α → β)
    (valid : α → T → Prop) (ε : ℝ) : Prop :=
  ∃ (K : Kernel α T) (δ : AddChar T ℂ → ℝ),
    failure S keep valid K + ∑ ψ ∈ nontrivialChars T, δ ψ < ε ∧
    ∀ ψ : AddChar T ℂ, ψ ≠ 0 → ∀ P, ‖charBias S keep profile K ψ P‖ ≤ δ ψ

/-- The inverse cardinality gained in inversion cancels against the number
of atoms in the finite matrix comparison. -/
theorem FourierEstimate.matrixEstimate {S : Set α} (hS : S.Finite) {keep : α → Prop}
    {profile : α → β} {valid : α → T → Prop} {ε : ℝ}
    (h : FourierEstimate S keep profile valid ε) :
    MatrixEstimate S keep profile valid ε := by
  obtain ⟨K, δ, hδ, hb⟩ := h
  refine ⟨K, fun _ => (∑ ψ ∈ nontrivialChars T, δ ψ) / (Fintype.card T : ℝ), ?_,
    fun t P => atomError_le_of_charBias hS t P δ (fun ψ hψ => hb ψ hψ P)⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  exact hδ

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.row_inversion
#print axioms ECPoints.Conductor.HaarFinite.atom_inversion
#print axioms ECPoints.Conductor.HaarFinite.atomError_le_of_charBias
#print axioms ECPoints.Conductor.HaarFinite.FourierEstimate.matrixEstimate
