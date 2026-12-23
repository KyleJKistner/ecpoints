import MRField.Release.QADualityRegular

/-!
# The trace kernel coordinate

Use the primitive root itself rather than its inverse to represent the
positive shift. Thus the dual rotation uses inverse twists, and scalars
on the two sides use the same field embedding.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 5100
namespace QADuality.Regular
open MRField Orbit Matrix
open scoped Classical
variable (p a : ℕ) [hp : Fact p.Prime]
local notation "C" => Indices p a
local notation "H" => LastStep p a
local notation "t" => generator (p^(a+1))
local notation "h₀" => (generator (p^(a+1)))^(p^a)
local notation "R" => ℚ_[p]
local notation "L" => Cyclo.L p a
local notation "ζ" => Cyclo.zeta p a
local notation "W" => space p a

def expand : L →ₗ[R] W where
  toFun c := act p a c (seed p a)
  map_add' c d := by rw [map_add];rfl
  map_smul' c d := by rw [map_smul];rfl

theorem expand_mul (x y : L) :
    expand p a (x*y) = act p a x (expand p a y) := by
  change act p a (x*y) (seed p a) = _
  rw [map_mul]
  rfl

theorem expand_one : expand p a 1 = seed p a := by
  change act p a 1 (seed p a) = _
  rw [map_one]
  rfl

theorem injective : Function.Injective (expand p a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra ne
  have h := expand_mul p a x⁻¹ x
  rw [inv_mul_cancel₀ ne,expand_one,hx,map_zero] at h
  exact seed_ne p a h

theorem delta_range (f : C → R) : delta p a f ∈ LinearMap.range (expand p a) := by
  have e : f = ∑ i, f i • (Pi.single i 1 : C → R) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [e,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul,delta_single]
  apply Submodule.smul_mem
  obtain ⟨j,hj⟩ := coordinates _ i⁻¹
  refine ⟨ζ^j,?_⟩
  change act p a (ζ^j) (seed p a) = _
  rw [map_pow,zeta_act,← map_pow,hj]

theorem last_nontrivial : ζ^(p^a) - 1 ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  apply last_ne p a
  rw [← orderOf_dvd_iff_pow_eq_one,generator_order,(Cyclo.primitive p a).eq_orderOf,
    orderOf_dvd_iff_pow_eq_one]
  exact e

theorem delta_scalar (f : W) :
    delta p a f.val = act p a (ζ^(p^a) - 1) f := by
  rw [map_sub,map_one,map_pow,zeta_act,← map_pow]
  rfl

theorem surjective : Function.Surjective (expand p a) := by
  intro f
  obtain ⟨x,hx⟩ := delta_range p a f.val
  rw [delta_scalar] at hx
  refine ⟨(ζ^(p^a) - 1)⁻¹*x,?_⟩
  rw [expand_mul,hx,← Module.End.mul_apply,← map_mul,inv_mul_cancel₀ (last_nontrivial p a),map_one]
  rfl

def coord : W ≃ₗ[R] L :=
  (LinearEquiv.ofBijective (expand p a) ⟨injective p a,surjective p a⟩).symm

theorem coord_seed : coord p a (seed p a) = 1 :=
  by
    apply (coord p a).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact (expand_one p a).symm

theorem coord_rotate (f : W) :
    coord p a (rotate p a t f) = ζ * coord p a f := by
  apply (coord p a).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change _ = expand p a (ζ * coord p a f)
  rw [expand_mul,zeta_act]
  exact congrArg (rotate p a t) ((coord p a).symm_apply_apply f).symm

end QADuality.Regular
#print axioms QADuality.Regular.injective
#print axioms QADuality.Regular.surjective
#print axioms QADuality.Regular.coord
#print axioms QADuality.Regular.coord_rotate
