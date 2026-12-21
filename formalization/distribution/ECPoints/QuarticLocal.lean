import ECPoints.QuarticField
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.FieldTheory.Perfect

/-!
# One 11-adic embedding, two 5-adic embeddings

Containment of a quadratic subfield would make the quartic field
quadratic over that field, hence give a nonidentity automorphism.
Uniqueness of the embedding at eleven rules it out.
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5800
noncomputable section
namespace ECPoints.Example
open Polynomial Module PadicInt

instance cz : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
instance fin : FiniteDimensional ℚ K :=
  FiniteDimensional.of_fintype_basis (AdjoinRoot.powerBasis irreducible.ne_zero).basis

instance p5 : Fact (5:ℕ).Prime := ⟨by decide⟩
instance p11 : Fact (11:ℕ).Prime := ⟨by decide⟩

variable {p : ℕ} [Fact p.Prime]

theorem small_iff (z : ℤ_[p]) : ‖z‖ < 1 ↔ toZMod z = 0 := by
  rw [← RingHom.mem_ker,ker_toZMod,maximalIdeal_eq_span_p,Ideal.mem_span_singleton,
      norm_lt_one_iff_dvd]

theorem unit_of_residue {z : ℤ_[p]} (hz : toZMod z ≠ 0) : ‖z‖ = 1 :=
  le_antisymm (norm_le_one z) (not_lt.mp (fun e => hz ((small_iff _).mp e)))

def qder {R : Type*} [CommRing R] (x : R) := 4*x^3 - 6*x^2 + 30*x - 22

theorem q_der_eval {R : Type*} [CommRing R] (x : R) :
    (qpoly R).derivative.eval x = qder x := by
  simp [qpoly,qder,derivative_sub,derivative_add,derivative_mul,derivative_pow]
  ring

theorem qval_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    f (qval x) = qval (f x) := by simp [qval,map_ofNat]

theorem lift_unique (a : ℕ) (h : qval (a:ZMod p) = 0) (hd : qder (a:ZMod p) ≠ 0) :
    ∃ z : ℤ_[p], qval z = 0 ∧ toZMod z = a ∧
       ∀ z' : ℤ_[p], qval z' = 0 → toZMod z' = a → z' = z := by
  have hn : ‖(qpoly ℤ_[p]).eval (a:ℤ_[p])‖ < 1 := by
    rw [q_eval,small_iff,qval_map,map_natCast]
    exact h
  have hu : ‖(qpoly ℤ_[p]).derivative.eval (a:ℤ_[p])‖ = 1 := by
    apply unit_of_residue
    rw [q_der_eval]
    simpa [qder,map_ofNat] using hd
  have hl : ‖(qpoly ℤ_[p]).eval (a:ℤ_[p])‖ < ‖(qpoly ℤ_[p]).derivative.eval (a:ℤ_[p])‖ ^ 2 := by
    rwa [hu,one_pow]
  obtain ⟨z,e,c,_,uni⟩ := hensels_lemma hl
  rw [q_eval] at e
  rw [hu,small_iff,map_sub,map_natCast,sub_eq_zero] at c
  refine ⟨z,e,c,fun w ew cw => uni w ?_ ?_⟩
  · rwa [q_eval]
  · rwa [hu,small_iff,map_sub,map_natCast,sub_eq_zero]

theorem lift_embedding {z : ℤ_[p]} (hz : qval z = 0) :
    ∃ f : K →ₐ[ℚ] ℚ_[p], f theta = (z:ℚ_[p]) := by
  have h : aeval (z:ℚ_[p]) (qpoly ℚ) = 0 := by
    rw [q_aeval,← PadicInt.algebraMap_apply,← qval_map,hz,map_zero]
  exact ⟨AdjoinRoot.liftHom _ _ h, AdjoinRoot.liftHom_root _ h⟩

theorem unique_eleven :
    ∃ f : K →ₐ[ℚ] ℚ_[11], ∀ g : K →ₐ[ℚ] ℚ_[11], g = f := by
  obtain ⟨z,hz,_,uniq⟩ := lift_unique (p := 11) 5 (by decide) (by decide)
  obtain ⟨f,hf⟩ := lift_embedding hz
  refine ⟨f,fun g => AdjoinRoot.algHom_ext ?_⟩
  change g theta = f theta
  have hq : qval (g theta) = 0 := by
    rw [show qval (g theta) = g (qval theta) from by simp [qval,map_ofNat],theta_root,map_zero]
  have hint : IsIntegral ℤ_[11] (g theta) := by
    exact ⟨qpoly _,q_monic _,by rw [eval₂_eq_eval_map,q_map,q_eval]; exact hq⟩
  obtain ⟨w,hw⟩ := (isIntegrallyClosed_iff ℚ_[11]).mp (inferInstance : IsIntegrallyClosed ℤ_[11]) hint
  have e : qval w = 0 := by
    apply (IsFractionRing.injective ℤ_[11] ℚ_[11])
    rw [qval_map,hw,hq,map_zero]
  have one : ∀ t : ZMod 11, qval t = 0 → t = 5 := by decide +kernel
  have e' := one (toZMod w) (by rw [← qval_map,e,map_zero])
  rw [hf,← hw,uniq w e e']
  rfl

open IntermediateField in
theorem rational_of_unique {F : Type} [Field F] [CharZero F] [FiniteDimensional ℚ F]
    (hd : finrank ℚ F = 4) (hu : ∃ f : F →ₐ[ℚ] ℚ_[11], ∀ g : F →ₐ[ℚ] ℚ_[11], g = f)
    (x : F) (q : ℚ) (eq : x^2 = (q:F)) :
    ∃ r : ℚ, (r:F) = x := by
  let L := ℚ⟮x⟯
  have h : finrank ℚ L ≤ 2 := by
    rw [show L = ℚ⟮x⟯ from rfl,IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x)]
    have deg := minpoly.min ℚ x (monic_X_pow_sub_C q (show 2 ≠ 0 by decide))
      (by simp [eq])
    exact (natDegree_le_natDegree deg).trans (natDegree_X_pow_sub_C.le)
  have hpos : 0 < finrank ℚ L := Module.finrank_pos
  rcases show finrank ℚ L = 1 ∨ finrank ℚ L = 2 by omega with h₁|h₂
  · have e := IntermediateField.finrank_eq_one_iff.mp h₁
    have hx : x ∈ L := IntermediateField.mem_adjoin_simple_self _ _
    rw [e,IntermediateField.mem_bot] at hx
    simpa using hx
  · have fdim := Module.finrank_mul_finrank ℚ L F
    rw [hd,h₂] at fdim
    have two : finrank L F = 2 := by omega
    letI : Algebra.IsQuadraticExtension L F := ⟨two⟩
    obtain ⟨f,hf⟩ := hu
    have hb : Fintype.card (F ≃ₐ[L] F) ≤ 1 := by
      apply Fintype.card_le_one_iff.mpr
      intro g₁ g₂
      have e := (hf (f.comp (g₁.restrictScalars ℚ).toAlgHom)).trans
        (hf (f.comp (g₂.restrictScalars ℚ).toAlgHom)).symm
      exact AlgEquiv.ext (fun a => f.injective (DFunLike.congr_fun e a))
    rw [IsGalois.card_aut_eq_finrank, two] at hb
    omega

open IntermediateField in
theorem no_quadratic (x : K) (q : ℚ) (eq : x^2 = (q:K)) :
    ∃ r : ℚ, (r:K) = x :=
  rational_of_unique degree_four unique_eleven x q eq

end ECPoints.Example

#print axioms ECPoints.Example.no_quadratic
