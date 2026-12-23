import MRField.PeakTest
import MRField.Release.QACornerTower
import MRField.Release.QACornerResidue
import MRField.Release.ScoutDigitForm

/-! # The finite test defined by the two first levels of a descended pairing -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace MRField.FinitePair
open MRChecks MRChecks.Power MRChecks.Scored QACorner MRScout MRScout.Tower MRScout.Reduction
open scoped Classical
variable {p t : ℕ} [Fact p.Prime] {U M : Type} [AddCommGroup U]
    [Module (Coeff.O p t) U] [AddCommGroup M] {E : AddMonoid.End M}
    (q : Readings (Coeff.pi p t) U E)
local notation "π" => Coeff.pi p t

theorem read_zero (x : U) : q.cut 1 (π • x) = 0 :=
  Subtype.ext ((q.step 1 x).trans ((q.down 0 x).trans (q.zero x)))

def reduce [Module (ZMod p) (level E 1)] :
    Generators.Reduction (p := p) π U (level E 1) where
  val := q.cut 1
  scalar := QACorner.residue p t
  zero := QACorner.residue_pi p t
  linear := QACorner.residue_smul (q.cut 1) (read_zero q)

variable {K : Type} [Field K] [NumberField K]
    {N : Type} [AddCommGroup N] {F : AddMonoid.End N} {c : ℕ}
    {P : MRScout.Tower.Family E (Additive (AlgebraicClosure K)ˣ)}
    (f : Cover P F c) (h : ∀ x : level E 1, p • x = 0)
    {k l colors d : ℕ} {L V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (Coeff.O p t) V] [Module (Coeff.O p t) W]
    {D : Data (Coeff.pi p t) l k colors L U V} {T : Table k L}
    {j : Fin colors} {B : Set (Fin k)} {r : V →ₗ[Coeff.O p t] W}
    (left : Readings (Coeff.pi p t) (D.P T j B) E)
    (right : Readings (Coeff.pi p t) W F) (a : Peak (D.Q T j B) r (Coeff.pi p t) d)

def testing : D.Test T j B p := by
  letI := AddCommGroup.zmodModule h
  letI := AddCommGroup.zmodModule (MRScout.Residue.dual_exponent f h)
  exact a.test (D := D) (t := T) (c := j) (B := B) (reduce left) (reduce right)
    (left.surjective 1) (fun y hy => right.kernel 1 y (congrArg Subtype.val hy))
    (MRScout.Residue.linear f h) (MRScout.Residue.separates f h)

theorem testing_eval (x : D.P T j B) (y : D.Q T j B) :
    let w := testing f h left right a
    w.eval (w.x.val x) (w.y.val y) =
    MRScout.Residue.value f h (left.cut 1 x) (right.cut 1 (a.divide y)) := rfl

end MRField.FinitePair
#print axioms MRField.FinitePair.reduce
#print axioms MRField.FinitePair.testing
#print axioms MRField.FinitePair.testing_eval
