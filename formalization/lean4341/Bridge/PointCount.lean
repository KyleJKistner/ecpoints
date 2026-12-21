import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.Index
import ECPoints.LiftProfile

noncomputable section
set_option autoImplicit false
/-!
# Counts for any finitely generated abelian group

The finite torsion correction is essential when working with finite levels.
-/
namespace ECPoints.FG
open Module Submodule
variable (M : Type*) [AddCommGroup M] [Module.Finite ℤ M]

theorem split :
    Nonempty (M ≃+ (Submodule.torsion ℤ M) × (Fin (finrank ℤ M) → ℤ)) := by
  let T := Submodule.torsion ℤ M
  have hr : finrank ℤ (M ⧸ T) = finrank ℤ M :=
    congrArg Cardinal.toNat (rank_quotient_eq_of_le_torsion (show T ≤ torsion ℤ M from le_rfl))
  obtain ⟨f,hf⟩ := Module.projective_lifting_property _ LinearMap.id T.mkQ_surjective
  have ex : T.subtype.range = T.mkQ.ker := by rw [range_subtype,ker_mkQ]
  let e := (lequivProdOfRightSplitExact T.injective_subtype ex hf).symm
  rw [← hr]
  exact ⟨e.toAddEquiv.trans ((AddEquiv.refl _).prodCongr
    (finBasis ℤ (M ⧸ T)).equivFun.toAddEquiv)⟩

theorem finite : Finite (torsion ℤ M) :=
  Module.finite_of_fg_torsion _ torsion_isTorsion

section Quotient
variable (G : Type*) [AddCommGroup G] (n : ℕ)

abbrev mult : G →+ G := nsmulAddMonoidHom n
abbrev Q := G ⧸ (mult G n).range

theorem finite_count [Finite G] : Nat.card (Q G n) = Nat.card (mult G n).ker := by
  have h : Nat.card (mult G n).ker * Nat.card (mult G n).range = Nat.card G := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (mult G n)).toEquiv]
    exact (mult G n).ker.card_mul_index
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (mult G n).range))
  exact (mult G n).range.index_mul_card.trans h.symm

omit [Module.Finite ℤ M] in
def reduction {r : ℕ} (e : M ≃+ G × (Fin r → ℤ)) :
    M →+ Q G n × (Fin r → ZMod n) where
  toFun x := (QuotientAddGroup.mk' (mult G n).range (e x).1, fun i => ((e x).2 i : ZMod n))
  map_zero' := by simp; rfl
  map_add' x y := by
    apply Prod.ext
    · simp
    · funext i
      simp

variable {G} {r : ℕ} (e : M ≃+ G × (Fin r → ℤ))
omit [Module.Finite ℤ M]

theorem red_onto : Function.Surjective (reduction M G n e) := by
  rintro ⟨z,a⟩
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  choose b hb using fun i => ZMod.intCast_surjective (a i)
  exact ⟨e.symm (t,b),by simp [reduction,hb]⟩

theorem red_ker : (reduction M G n e).ker = (mult M n).range := by
  ext x
  constructor
  · intro hx
    change (reduction M G n e) x = 0 at hx
    have h₁ : (e x).1 ∈ (mult G n).range :=
      (QuotientAddGroup.eq_zero_iff _).mp (congrArg Prod.fst hx)
    have h₂ (i : Fin r) : (n:ℤ) ∣ (e x).2 i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (congrArg Prod.snd hx) i)
    obtain ⟨t,ht⟩ := h₁
    choose b hb using h₂
    refine ⟨e.symm (t,b),e.injective ?_⟩
    change e (n • _) = _
    rw [map_nsmul,e.apply_symm_apply]
    exact Prod.ext ht (funext fun i => (nsmul_eq_mul n (b i)).trans (hb i).symm)
  · rintro ⟨y,rfl⟩
    rw [AddMonoidHom.mem_ker]
    change reduction M G n e (n • y) = _
    apply Prod.ext
    · change QuotientAddGroup.mk' _ (e (n • y)).1 = 0
      rw [map_nsmul]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨(e y).1,rfl⟩
    · funext i
      change ((e (n • y)).2 i : ZMod n) = 0
      rw [map_nsmul,Prod.smul_snd,Pi.smul_apply,nsmul_eq_mul]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_mul_right _ _)

include e in
theorem quotient_count [Finite G] :
    Nat.card (Q M n) = Nat.card (mult G n).ker * n^r := by
  have h := QuotientAddGroup.quotientKerEquivOfSurjective _ (red_onto M n e)
  change Nat.card (M ⧸ (mult M n).range) = _
  rw [← red_ker M n e, Nat.card_congr h.toEquiv, Nat.card_prod,Nat.card_fun,
    Nat.card_zmod,Nat.card_fin,finite_count]

end Quotient

theorem point_count (n : ℕ) :
    Nat.card (Q M n) = Nat.card (mult (torsion ℤ M) n).ker * n^finrank ℤ M := by
  let _ := finite M
  exact quotient_count M n (split M).some

end ECPoints.FG
#print axioms ECPoints.FG.point_count
