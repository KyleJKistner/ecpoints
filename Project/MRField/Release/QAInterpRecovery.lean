import MRField.Release.QAInterpDigits

/-! Recover the precise divided differences from the proper evaluations
alone. The result applies to a raw polynomial obtained via panel_corner
or option_corner, without choosing another polynomial. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace QAInterp
open MRChecks.Power MRChecks.Raw MRChecks.Interpolation Finset
open scoped Classical

variable {R T G ι : Type} [CommRing R] [AddCommGroup T] [Module R T]
  [DecidableEq ι] (π : R)

theorem diff_of_eval (X : Finset ι → T) (B H : Finset ι) (dis : Disjoint B H)
    (Y : Finset ι → T) (read : ∀ S ⊆ H, eval π Y S = X (B ∪ S)) :
    diff X B H = π^#H • Y H := by
  let Z := fun S => diff X B S - π^#S • Y S
  apply sub_eq_zero.mp
  apply coeff_zero (1 : R) (fun _ _ h => by simpa using h) Z H
  intro S hS
  simp only [eval,Z,one_pow,one_smul,sum_sub_distrib,reconstruct X B S (dis.mono_right hS)]
  exact sub_eq_zero.mpr (read S hS).symm

theorem recover_raw (X : Finset ι → G → T) (D : Finset ι)
    (raw : G → Finset ι → T)
    (read : ∀ g, ∀ H ⊂ D, eval π (raw g) H = X H g) (H : Finset ι) (hh : H ⊂ D) :
    diff X ∅ H = π^#H • (fun g => raw g H) := by
  refine diff_of_eval π X ∅ H (by simp) (fun S g => raw g S) ?_
  intro S hs
  funext g
  simpa only [eval,Finset.sum_apply,Pi.smul_apply,empty_union] using
    read g S (Finset.ssubset_of_subset_of_ssubset hs hh)

theorem unique_raw (reg : regular π T) (X : Finset ι → G → T) (D : Finset ι)
    (raw raw' : G → Finset ι → T)
    (read : ∀ g, ∀ H ⊂ D, eval π (raw g) H = X H g)
    (read' : ∀ g, ∀ H ⊂ D, eval π (raw' g) H = X H g)
    (H : Finset ι) (hh : H ⊂ D) (g : G) : raw g H = raw' g H :=
  reg #H ((congrFun (recover_raw π X D raw read H hh) g).symm.trans
    (congrFun (recover_raw π X D raw' read' H hh) g))

end QAInterp
#print axioms QAInterp.diff_of_eval
#print axioms QAInterp.recover_raw
#print axioms QAInterp.unique_raw
