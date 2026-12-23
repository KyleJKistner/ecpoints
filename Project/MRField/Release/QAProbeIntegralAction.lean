import MRChecks.Expansion
import Mathlib.Algebra.Module.Pi

/-! The action before reduction. Vertex evaluation detects every integral
coefficient by regularity of the uniformizer. Thus the group law follows
from the character factors without any choice of coordinate order. -/
noncomputable section
set_option autoImplicit false
namespace QAProbe
open MRChecks.Power MRChecks.Action MRChecks.Interpolation Finset

structure GridAction (G : Type) [Group G] {R : Type} [CommRing R] (π : R)
    (ι U : Type) [AddCommGroup U] [Module R U] where
  base : G →* Module.End R U
  a : G → ι → R
  one : ∀ i, a 1 i = 0
  law : ∀ g h i, a (g*h) i = a g i + a h i + π * a g i * a h i

namespace GridAction
variable {G R ι U : Type} [Group G] [CommRing R] [DecidableEq ι]
    [AddCommGroup U] [Module R U] {π : R} (D : GridAction G π ι U)

theorem factor_mul (I : Finset ι) (d : List ι) (g h : G) :
    factor π (D.a (g*h)) I d = factor π (D.a g) I d * factor π (D.a h) I d := by
  induction d with
  | nil => simp [factor]
  | cons i d ih =>
    by_cases hi : i ∈ I <;> simp only [factor,hi,↓reduceIte,ih,D.law] <;> ring

theorem factor_one (I : Finset ι) (d : List ι) : factor π (D.a 1) I d = 1 := by
  induction d with
  | nil => rfl
  | cons i d ih => simp [factor,ih,D.one]

def twist (d : List ι) (I : Finset ι) : G →* Module.End R U where
  toFun g := factor π (D.a g) I d • D.base g
  map_one' := by rw [D.factor_one,map_one,one_smul]
  map_mul' g h := by
    ext x
    simp only [D.factor_mul,map_mul,LinearMap.smul_apply,Module.End.mul_apply,
      map_smul,mul_smul]
    exact smul_comm _ _ _

def integral (d : List ι) (g : G) (f : Finset ι → U) : Finset ι → U :=
  act π (D.a g) d (fun H => D.base g (f H))

theorem integral_eval (d : List ι) (g : G) (f : Finset ι → U) (I : Finset ι) :
    eval π (D.integral d g f) I = D.twist d I g (eval π f I) := by
  rw [integral,eval_act,apply_map]
  rfl

omit [DecidableEq ι] in
theorem detect (reg : regular π U) {f h : Finset ι → U}
    (eq : ∀ I, eval π f I = eval π h I) : f = h := by
  funext H
  apply sub_eq_zero.mp
  refine coeff_zero π (fun n u hu => reg n (hu.trans (smul_zero _).symm))
    (fun I => f I - h I) H (fun I _ => ?_)
  simpa only [eval,smul_sub,sum_sub_distrib] using sub_eq_zero.mpr (eq I)

def whole (reg : regular π U) (d : List ι) : G →* Module.End R (Finset ι → U) where
  toFun g :=
    { toFun := D.integral d g
      map_add' := by
        intro f h
        refine detect reg (fun I => ?_)
        rw [D.integral_eval]
        have plus (x y : Finset ι → U) :
            eval π (x+y) I = eval π x I + eval π y I := by
          simp only [eval,Pi.add_apply,smul_add,sum_add_distrib]
        rw [plus,plus,map_add,D.integral_eval,D.integral_eval]
      map_smul' := by
        intro r f
        refine detect reg (fun I => ?_)
        have scale (x : Finset ι → U) : eval π (r • x) I = r • eval π x I := by
          simp only [eval,Pi.smul_apply,smul_sum,smul_comm r]
        rw [D.integral_eval,scale,map_smul,RingHom.id_apply,scale,D.integral_eval] }
  map_one' := by
    apply LinearMap.ext
    intro f
    change D.integral d 1 f = f
    exact detect reg fun I => by rw [D.integral_eval,map_one,Module.End.one_apply]
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro f
    change D.integral d (g*h) f = D.integral d g (D.integral d h f)
    exact detect reg fun I => by
      rw [D.integral_eval,D.integral_eval,D.integral_eval,map_mul,Module.End.mul_apply]

end GridAction
end QAProbe

#print axioms QAProbe.GridAction.twist
#print axioms QAProbe.GridAction.integral_eval
#print axioms QAProbe.GridAction.detect
#print axioms QAProbe.GridAction.whole
