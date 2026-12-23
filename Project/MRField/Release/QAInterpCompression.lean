import MRField.Release.QAInterpRelattice
import MRField.Release.QACornerDivide

/-! An inclusion containing the e-th power gives a linear map in
the direction required by the native division construction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
namespace QAInterp.Scaled
open MRChecks.Power
open scoped Classical
variable {R V U : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup U] [Module R U] {π : R} {e h : ℕ}
    (inc : U →ₗ[R] V) (inj : Function.Injective inc)
    (inside : ∀ z : V, π^e • z ∈ LinearMap.range inc)

def compress : V →ₗ[R] U where
  toFun v := (inside v).choose
  map_add' x y := inj (by
    rw [map_add,(inside (x+y)).choose_spec,(inside x).choose_spec,(inside y).choose_spec,smul_add])
  map_smul' a x := inj (by
    rw [RingHom.id_apply,map_smul,(inside (a • x)).choose_spec,(inside x).choose_spec,smul_comm])

local notation "f" => compress inc inj inside
theorem compress_val (v : V) : inc (f v) = π^e • v := (inside v).choose_spec

theorem compress_inc (u : U) : f (inc u) = π^e • u :=
  inj ((compress_val inc inj inside _).trans (map_smul inc _ _).symm)

theorem compress_commute (a : Module.End R V) (b : Module.End R U)
    (comm : ∀ x, inc (b x) = a (inc x)) (v : V) :
    f (a v) = b (f v) := by
  apply inj
  rw [compress_val,comm,compress_val,map_smul]

theorem compress_divisible (v : V) (u : U) (eq : v = π^h • inc u) :
    f v = π^(e+h) • u := by
  rw [eq,map_smul,compress_inc,smul_comm,pow_add,mul_smul]

theorem compress_cancel (reg : regular π V) (v : V) (u : U)
    (eq : f v = π^(e+h) • u) : v = π^h • inc u := by
  apply reg e
  change π^e • v = π^e • (π^h • inc u)
  rw [← compress_val inc inj inside,eq,map_smul,pow_add,mul_smul]

end QAInterp.Scaled
#print axioms QAInterp.Scaled.compress
#print axioms QAInterp.Scaled.compress_val
#print axioms QAInterp.Scaled.compress_inc
#print axioms QAInterp.Scaled.compress_commute
#print axioms QAInterp.Scaled.compress_divisible
#print axioms QAInterp.Scaled.compress_cancel
