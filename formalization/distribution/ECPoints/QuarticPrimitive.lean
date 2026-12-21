import ECPoints.QuarticFamily
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-!
# Primitivity of the quartic fields

A proper intermediate field of a quartic would leave a quadratic extension
at the top, hence a nonidentity automorphism. A unique 11-adic embedding
excludes this. We state the conclusion for the fields in the rank theorem.
-/

set_option autoImplicit false

namespace ECPoints
open Module IntermediateField

theorem primitive_of_unique {F : Type} [Field F] [CharZero F] [FiniteDimensional ℚ F]
    (hd : finrank ℚ F = 4) (hu : ∃ f : F →ₐ[ℚ] ℚ_[11], ∀ g : F →ₐ[ℚ] ℚ_[11], g = f)
    (L : IntermediateField ℚ F) : L = ⊥ ∨ L = ⊤ := by
  have h := finrank_mul_finrank ℚ L F
  rw [hd] at h
  have h₁ : 0 < finrank ℚ L := Module.finrank_pos
  have h₂ : 0 < finrank L F := Module.finrank_pos
  by_cases base : finrank ℚ L = 1
  · exact Or.inl (IntermediateField.finrank_eq_one_iff.mp base)
  by_cases top : finrank L F = 1
  · right
    apply IntermediateField.eq_of_le_of_finrank_eq le_top
    rw [IntermediateField.finrank_top', hd]
    simpa [top] using h
  have two : finrank L F = 2 := by
    have lower : 2 * finrank L F ≤ 4 :=
      (Nat.mul_le_mul_right _ (show 2 ≤ finrank ℚ L by omega)).trans h.le
    omega
  letI : Algebra.IsQuadraticExtension L F := ⟨two⟩
  obtain ⟨f,hf⟩ := hu
  have bound : Fintype.card (F ≃ₐ[L] F) ≤ 1 := by
    apply Fintype.card_le_one_iff.mpr
    intro g₁ g₂
    have e := (hf (f.comp (g₁.restrictScalars ℚ).toAlgHom)).trans
      (hf (f.comp (g₂.restrictScalars ℚ).toAlgHom)).symm
    exact AlgEquiv.ext (fun a => f.injective (DFunLike.congr_fun e a))
  rw [IsGalois.card_aut_eq_finrank, two] at bound
  omega

theorem Example.primitive (L : IntermediateField ℚ Example.K) : L = ⊥ ∨ L = ⊤ :=
  primitive_of_unique Example.degree_four Example.unique_eleven L

namespace Lines.Line
open Descent WeierstrassCurve WeierstrassCurve.Affine

theorem primitive_rank_gain (l : Line) :
    finrank ℚ l.K = 4 ∧
    (∀ L : IntermediateField ℚ l.K, L = ⊥ ∨ L = ⊤) ∧
    Module.rank ℤ E0⟮ℚ⟯ + 2 ≤ Module.rank ℤ E0⟮l.K⟯ :=
  ⟨l.degree_four, primitive_of_unique l.degree_four l.unique_eleven, l.rank_gain⟩

end Lines.Line
end ECPoints
