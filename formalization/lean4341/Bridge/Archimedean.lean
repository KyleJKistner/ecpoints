import Bridge.FiniteLevel
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Archimedean local test over the rationals

Every class of odd order has trivial restriction in the real
Weil–Châtelet group. Lift independence handles the model of the
completion and the choice of algebraic closures.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4400

namespace ECPoints.Bridge
open SAV NumberField
open scoped BigOperators

theorem real_order : Nat.card (GK ℝ) = 2 := by
  let _ : IsAlgClosure ℝ ℂ := ⟨inferInstance,inferInstance⟩
  let e := IsAlgClosure.equiv ℝ (AlgebraicClosure ℝ) ℂ
  have := e.symm.toLinearEquiv.finiteDimensional
  rw [IsGalois.card_aut_eq_finrank,e.toLinearEquiv.finrank_eq,Complex.finrank_real_complex]

variable (A : AbVar ℚ)

theorem real_two (x : A.H1 ℝ) : 2 • x = 0 := by
  classical
  have : Finite (GK ℝ) := Nat.finite_of_card_ne_zero (by rw [real_order]; decide)
  let := Fintype.ofFinite (GK ℝ)
  have c : Fintype.card (GK ℝ) = 2 := by rw [← Nat.card_eq_fintype_card,real_order]
  obtain ⟨z,rfl⟩ := A.mkClass_surjective ℝ x
  rw [← map_nsmul,AbVar.mkClass_eq_zero]
  refine ⟨-(∑ g, z.val g),Subtype.ext ?_⟩
  funext g
  rw [AbVar.d_apply,map_neg,map_sum]
  have e (h : GK ℝ) : A.act g (z.val h) = z.val (g*h) - z.val g := by
    rw [z.property.2]
    abel
  simp only [e,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,c]
  rw [show (∑ h, z.val (g*h)) = ∑ h, z.val h from Equiv.sum_comp (Equiv.mulLeft g) z.val]
  change _ = (2 : ℕ) • z.val g
  abel

theorem real_odd {n : ℕ} (hn : Odd n) (x : A.H1 ℝ) (hx : n • x = 0) : x = 0 := by
  obtain ⟨k,rfl⟩ := hn
  rw [add_smul,mul_comm,mul_smul,real_two,smul_zero,zero_add,one_smul] at hx
  exact hx

variable {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (f : Lift ℚ ℚ K) (g : Lift ℚ ℚ L)

theorem zero_res (e : K →ₐ[ℚ] L) (x : A.H1 ℚ) (h : A.res f x = 0) :
    A.res g x = 0 := by
  have v := A.res_eq g ((Lift.of e).comp f) (Subsingleton.elim ..)
  rw [v,A.res_comp,h,map_zero]

theorem zero_equiv (e : K ≃ₐ[ℚ] L) (x : A.H1 ℚ) :
    A.res f x = 0 ↔ A.res g x = 0 :=
  ⟨zero_res A f g e.toAlgHom x,zero_res A g f e.symm.toAlgHom x⟩

theorem real_equiv (v : InfinitePlace ℚ) : Nonempty ((Place.infinite v).Completion ≃+* ℝ) := by
  have hv : v.IsReal := InfinitePlace.isReal_iff.mpr
    (ComplexEmbedding.isReal_iff.mpr (Subsingleton.elim ..))
  exact ⟨InfinitePlace.Completion.ringEquivRealOfIsReal hv⟩

theorem real_place {n : ℕ} (hn : Odd n) (x : A.H1 ℚ) (hx : n • x = 0)
    (e : K ≃+* ℝ) : A.res f x = 0 := by
  let t := Lift.of (Algebra.ofId ℚ ℝ)
  apply (zero_equiv A f t e.toRatAlgEquiv x).mpr
  exact real_odd A hn _ (by rw [← map_nsmul,hx,map_zero])

end ECPoints.Bridge

#print axioms ECPoints.Bridge.real_place
