import MRField.Release.ScoutIntegral
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The Rosati adjoint on the period lattice

A real adjoint commutes with the complex structure and agrees on
rational periods with the rational adjoint. Clear its denominators
before attempting algebraic descent.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace QADuality.Rosati
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open scoped Classical
attribute [local instance] MRScout.Analytic.exponential
variable {k : Type} [Field k] {G : AGp (Sp k)} {s : (Sp k).pt ℂ}
    (P : G.Riemann s)
local notation "V" => G.Lie s

/-- Complex linearity is a consequence of compatibility with the complex structure. -/
theorem complexAdjoint (f : V →ₗ[ℂ] V) :
    ∃ g : V →ₗ[ℂ] V, ∀ x y, P.form (f x) y = P.form x (g y) := by
  let u := LinearMap.BilinForm.leftAdjointOfNondegenerate P.form P.form_nondegenerate (f.restrictScalars ℝ)
  have eq (x y : V) : P.form (u x) y = P.form x (f y) :=
    LinearMap.BilinForm.isAdjointPairLeftAdjointOfNondegenerate P.form P.form_nondegenerate (f.restrictScalars ℝ) x y
  have iu (x : V) : u (Complex.I • x) = Complex.I • u x := by
    apply sub_eq_zero.mp
    apply P.form_nondegenerate.1
    intro y
    rw [map_sub,LinearMap.sub_apply,eq,P.skew_I,P.skew_I,eq,map_smul f,sub_self]
  let g : V →ₗ[ℂ] V := { u with map_smul' := AGp.Mark.linear_of_map_I u iu }
  refine ⟨g,fun x y => ?_⟩
  change P.form (f x) y = P.form x (u y)
  rw [P.skew (f x) y,P.skew x (u y),eq]

/-- Equality of the maps into the real dual on a spanning set detects the
rational adjoint even if the integral pairing has non-unit determinant. -/
theorem rational (ha : G.AbVar) (f : G ⟶ G) (g : V →ₗ[ℂ] V)
    (eq : ∀ x y, P.form (f.d s x) y = P.form x (g y)) :
    ∀ y ∈ G.latticeQ s, g y ∈ G.latticeQ s := by
  let u := LinearMap.BilinForm.leftAdjointOfNondegenerate P.ratForm (P.ratForm_nondegenerate ha) (f.dQ s)
  intro y hy
  let w : G.latticeQ s := ⟨y,hy⟩
  have e (v : G.latticeQ s) : P.ratForm (u w) v = P.ratForm w (f.dQ s v) :=
    LinearMap.BilinForm.isAdjointPairLeftAdjointOfNondegenerate P.ratForm (P.ratForm_nondegenerate ha) (f.dQ s) w v
  have h : P.form (u w).val = P.form (g y) := by
    refine LinearMap.ext_on (ha.span_latticeQ s) fun x hx => ?_
    have h' := congrArg (fun z : ℚ => (z : ℝ)) (e ⟨x,hx⟩)
    simp only [P.ratForm_cast,dQ_val] at h'
    change P.form (u w).val x = P.form y (f.d s x) at h'
    rw [h',P.skew y _,eq,← P.skew]
  have he : (u w).val = g y := by
    apply sub_eq_zero.mp
    apply P.form_nondegenerate.1
    intro x
    rw [map_sub,h,sub_self]
    rfl
  exact he ▸ (u w).property

theorem integral (ha : G.AbVar) (f : G ⟶ G) :
    ∃ d : ℕ, 0 < d ∧ ∃ (g : V →ₗ[ℂ] V) (t : G.lattice s →ₗ[ℤ] G.lattice s),
      (∀ w, g w.val = (t w).val) ∧
      ∀ v w, P.intForm ((d • f).dZ s v) w = P.intForm v (t w) := by
  obtain ⟨a,ha'⟩ := complexAdjoint P (f.d s)
  obtain ⟨d,hd,hm⟩ := exists_nsmul_maps_lattice (rational P ha f a ha')
  let g : V →ₗ[ℂ] V := d • a
  let t := (g.restrictScalars ℤ).restrict (show ∀ v ∈ G.lattice s, g v ∈ G.lattice s from hm)
  refine ⟨d,hd,g,t,fun _ => rfl,fun v w => ?_⟩
  apply Int.cast_injective (α := ℝ)
  rw [P.intForm_cast,P.intForm_cast,dZ_val]
  change P.form ((d • f).d s v.val) w.val = P.form v.val (d • a w.val)
  simp [ha']

end QADuality.Rosati
#print axioms QADuality.Rosati.complexAdjoint
#print axioms QADuality.Rosati.rational
#print axioms QADuality.Rosati.integral
