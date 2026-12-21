import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A degree-four field for the explicit two-point example

The reciprocal polynomial of 9x^4 - 22x^3 + 15x^2 - 2x + 1.
Irreducibility is certified by exhaustive reduction modulo 13.
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
namespace ECPoints.Example
open Polynomial Module
noncomputable section

def qpoly (R : Type*) [CommRing R] : R[X] :=
  X^4 - 2*X^3 + 15*X^2 - 22*X + 9

def qval {R : Type*} [CommRing R] (x : R) := x^4 - 2*x^3 + 15*x^2 - 22*x + 9

theorem q_monic (R : Type*) [CommRing R] [Nontrivial R] : (qpoly R).Monic := by
  unfold qpoly
  monicity!

theorem q_degree (R : Type*) [CommRing R] [Nontrivial R] : (qpoly R).natDegree = 4 := by
  unfold qpoly
  compute_degree!

theorem q_eval {R : Type*} [CommRing R] (x : R) : (qpoly R).eval x = qval x := by
  simp [qpoly, qval]

theorem q_aeval {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    aeval x (qpoly ℚ) = qval x := by
  simp [qpoly, qval, map_ofNat]

theorem q_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (qpoly R).map f = qpoly S := by simp [qpoly]

theorem monic_quad_repr {R : Type*} [CommRing R] (p : R[X]) (h : p.Monic)
    (e : p.natDegree = 2) :
    ∃ a b : R, p = X^2 + C a * X + C b := by
  refine ⟨p.coeff 1,p.coeff 0,?_⟩
  have hc := h.coeff_natDegree
  rw [e] at hc
  have u := p.as_sum_range_C_mul_X_pow
  rw [e] at u
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc,C_1] at u
  calc
    p = _ := u
    _ = _ := by ring

private theorem no_root : ∀ x : ZMod 13, qval x ≠ 0 := by decide +kernel

private theorem no_pair : ∀ a b : ZMod 13,
    let c := -2-a
    let d := 15-b-a*c
    b*d = 9 → a*d+b*c ≠ -22 := by decide +kernel

local instance p13 : Fact (13 : ℕ).Prime := ⟨by decide⟩
theorem mod13 : Irreducible (qpoly (ZMod 13)) := by
  apply (q_monic _).irreducible_iff_natDegree'.mpr
  constructor
  · intro e
    have h := q_degree (ZMod 13)
    rw [e,natDegree_one] at h
    contradiction
  intro f g hf hg hprod hm
  rw [Finset.mem_Ioc,q_degree] at hm
  have hfg := hf.natDegree_mul hg
  rw [hprod,q_degree] at hfg
  rcases show g.natDegree = 1 ∨ g.natDegree = 2 by omega with h|h
  · apply no_root (-(g.coeff 0))
    rw [← q_eval,← hprod,eval_mul]
    exact mul_eq_zero_of_right _ (by nth_rw 2 [hg.eq_X_add_C h]; simp)
  · obtain ⟨a,b,rfl⟩ := monic_quad_repr g hg h
    obtain ⟨c,d,rfl⟩ := monic_quad_repr f hf (by omega)
    have t (x : ZMod 13) : (x^2+c*x+d)*(x^2+a*x+b) = qval x := by
      rw [← q_eval, ← hprod]
      simp
    have e₀ : b*d = 9 := by simpa [qval,mul_comm] using t 0
    have e₁ := t 1
    have e₂ := t (-1)
    have e₃ := t 2
    unfold qval at e₁ e₂ e₃
    have hc : c = -2-a := by
      apply mul_left_cancel₀ (by decide : (6 : ZMod 13) ≠ 0)
      linear_combination e₃ - 3*e₁ - e₂ + 3*e₀
    have hd : d = 15-b-a*c := by
      apply mul_left_cancel₀ (by decide : (2 : ZMod 13) ≠ 0)
      linear_combination e₁ + e₂ - 2*e₀
    have he : a*d+b*c = -22 := by
      apply mul_left_cancel₀ (by decide : (2 : ZMod 13) ≠ 0)
      linear_combination e₁ - e₂ - 2*hc
    subst d
    subst c
    exact no_pair a b e₀ he

theorem irreducible : Irreducible (qpoly ℚ) := by
  have he : Irreducible (qpoly ℤ) := by
    apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 13))
      _ (q_monic _)
    rw [q_map]
    exact mod13
  have h := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (q_monic ℤ).isPrimitive).mp he
  rwa [q_map] at h

instance factQ : Fact (Irreducible (qpoly ℚ)) := ⟨irreducible⟩
abbrev K := AdjoinRoot (qpoly ℚ)

def theta : K := AdjoinRoot.root (qpoly ℚ)

theorem theta_root : qval theta = 0 := by
  rw [← q_aeval,theta,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]

theorem degree_four : finrank ℚ K = 4 := by
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis irreducible.ne_zero),
    AdjoinRoot.powerBasis_dim,q_degree]

end
end ECPoints.Example
