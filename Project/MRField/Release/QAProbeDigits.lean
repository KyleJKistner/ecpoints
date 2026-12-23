import MRField.Release.QAProbeNormalize

/-! Finite readings from a cleared lattice map. After multiplication by
π^d a lifted coefficient is the image of the original integral trace.
The residual digit, including the fallback zero, is determined at d+1. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace QAProbe
open MRField MRField.Orbit QAInterp MRChecks.Power
open Filter Finset
open scoped Classical

variable {p t : ℕ} [Fact p.Prime] {M V : Type} [AddCommGroup M] [AddCommGroup V]

/-- A residual reading for one sign. The finite level may include the
cost of clearing a rational projection, a lattice change and a scaling. -/
structure Digit (p t : ℕ) [Fact p.Prime] (M V : Type) [AddCommGroup M] [AddCommGroup V] where
  depth : ℕ
  read : Tate p t M → V
  zero : read 0 = 0
  congr : ∀ x y, x.val depth = y.val depth → read x = read y

namespace Digit
variable (D : Digit p t M V)

theorem locally {G : Type} [TopologicalSpace G] (f : G → Tate p t M)
    (hf : IsLocallyConstant fun g => (f g).val D.depth) :
    IsLocallyConstant fun g => D.read (f g) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun g =>
    (hf.eventually_eq g).mono fun _ e => D.congr _ _ e

theorem vanish {x : Tate p t M} (hx : x ∈ multiples (Coeff.pi p t) D.depth (Tate p t M)) :
    D.read x = 0 :=
  (D.congr x 0 ((value_zero x D.depth).mpr hx)).trans D.zero

variable {U : Type} [AddCommGroup U] [Module (Coeff.O p t) U]
    (f : Tate p t M →ₗ[Coeff.O p t] U) (d : ℕ) (red : U →+ V)
    (reg : regular (Coeff.pi p t) U) (kill : ∀ u, red (Coeff.pi p t • u) = 0)

def residual (x : Tate p t M) : V :=
  if h : ∃ u, f x = Coeff.pi p t ^ d • u then red h.choose else 0

include reg in
theorem residual_eq {x : Tate p t M} {u : U} (he : f x = Coeff.pi p t ^ d • u) :
    residual f d red x = red u := by
  have h : ∃ u, f x = Coeff.pi p t ^ d • u := ⟨u,he⟩
  rw [residual,dite_eq_left h]
  exact congrArg red (reg d (h.choose_spec.symm.trans he))

include reg kill in
theorem residual_add (x z : Tate p t M) :
    residual f d red (x + Coeff.pi p t ^ (d+1) • z) = residual f d red x := by
  let π := Coeff.pi p t
  have add : f (x + π^(d+1) • z) = f x + π^d • (π • f z) := by
    rw [map_add,map_smul,pow_succ π,mul_smul]
  by_cases h : ∃ u, f x = π^d • u
  · obtain ⟨u,hu⟩ := h
    have e : f (x + π^(d+1) • z) = π^d • (u + π • f z) := by rw [add,hu,smul_add]
    rw [residual_eq f d red reg e,residual_eq f d red reg hu,map_add,kill,add_zero]
  have ne : ¬ ∃ u, f (x + π^(d+1) • z) = π^d • u := by
    rintro ⟨u,hu⟩
    apply h
    refine ⟨u - π • f z,?_⟩
    rw [smul_sub,← hu,add,add_sub_cancel_right]
  rw [residual,residual,dite_eq_right ne,dite_eq_right h]

def cleared (reg : regular (Coeff.pi p t) U) (kill : ∀ u, red (Coeff.pi p t • u) = 0) :
    Digit p t M V where
  depth := d+1
  read := residual f d red
  zero := (residual_eq f d red reg (u := 0) (by rw [map_zero,smul_zero])).trans (map_zero red)
  congr x y e := by
    obtain ⟨z,hz⟩ := (value_zero (x-y) (d+1)).mp (sub_eq_zero.mpr e)
    have h : x = y + Coeff.pi p t ^ (d+1) • z := by rw [← hz,add_sub_cancel]
    rw [h,residual_add f d red reg kill]

/-- When the scaled coefficient exists the digit is its actual
reduction. No continuity assumption on the lattice or on the map. -/
theorem cleared_eq {x : Tate p t M} {u : U} (he : f x = Coeff.pi p t ^ d • u) :
    (cleared f d red reg kill).read x = red u :=
  residual_eq f d red reg he

end Digit
end QAProbe
#print axioms QAProbe.Digit.locally
#print axioms QAProbe.Digit.vanish
#print axioms QAProbe.Digit.residual_eq
#print axioms QAProbe.Digit.residual_add
#print axioms QAProbe.Digit.cleared
#print axioms QAProbe.Digit.cleared_eq
