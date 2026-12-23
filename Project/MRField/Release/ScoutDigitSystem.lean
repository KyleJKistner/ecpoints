import MRField.Release.ScoutDigitForm
import MRChecks.Bipair

/-!
# The two parities with the evaluation calculated from the scalar dual

The input consists only of the actual spaces of allowed pairs in the
slots and the number of remaining variables. The required separation
field is discharged by the finite character pairing.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace MRScout.Residue
open MRField MRScout.Tower MRScout.Reduction MRScout.Scalar
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {D : AddMonoid.End M} {F : AddMonoid.End N}
  {r c p : ℕ} [Fact p.Prime]
variable {P : Family D (Additive (AlgebraicClosure K)ˣ)} (f : Cover P F c)
  (h : ∀ x : level D r, p • x = 0)

open MRChecks.Bipair
variable {q : ℕ}
abbrev slots (q : ℕ) :=
  letI := AddCommGroup.zmodModule h
  letI := AddCommGroup.zmodModule (dual_exponent f h)
  Set (Fin q) → Submodule (ZMod p) (↥(level D r) × ↥(level F r))

def system (V : slots f h q) (left : Set (Fin q) → Set (Fin q) → ℕ) : System p q := by
  letI := AddCommGroup.zmodModule h
  letI := AddCommGroup.zmodModule (dual_exponent f h)
  exact {
    X := ↥(level D r)
    Y := ↥(level F r)
    xScalar := inferInstance
    yScalar := inferInstance
    pairing := linear f h
    separates := separates f h
    U := V
    remaining := left
  }

theorem either (V : slots f h q) (left : Set (Fin q) → Set (Fin q) → ℕ)
    (L R : Set (Fin q)) (odd : (2 : ZMod p) ≠ 0)
    (g : generates (system f h V left) L R) :
    detected (system f h V left) L R 0 ∨ detected (system f h V left) L R 1 :=
  consecutive _ _ _ odd g

end MRScout.Residue
#print axioms MRScout.Residue.system
#print axioms MRScout.Residue.either
