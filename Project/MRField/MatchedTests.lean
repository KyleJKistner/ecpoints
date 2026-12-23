import MRField.ReadTest
import MRField.FullTarget
import MRField.Release.QADualityAtPoints
import MRField.Release.QAInterpWorkingLattice
import MRField.Release.ScoutLatDigits

/-! # The scored pair from one geometric projection and the common divisor on the opposite lattice -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 12600
namespace MRField.FinitePair
open QADuality
attribute [local instance 5000] QAInterp.pieceAdd QAInterp.pieceModule
open MRField Orbit SAV QAInterp MRChecks.Power MRScout.Lattice
open scoped Classical
variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k) {p a : ℕ} [hp : Fact p.Prime]
open MRChecks.Power MRChecks.Scored
local notation "G" => GK k
local notation "Y" => QAInterp.Trace A p a
local notation "V" => Change.fibre A p a k
local notation "X" => Tors A p a k
local notation "D" => Change.D A p a k
local notation "E" => param A p a k
local notation "R" => Coeff.O p a
local notation "ϖ" => Coeff.pi p a
local notation "ρ" => QAInterp.rep (pointAction A k) p a
local notation "γ" => untwisted (pointAction A k) p a
open AlgebraicGeometry OAI.NumberTheory.Transcendence MRScout.Abelian
variable {A} [Algebra k ℂ] {L : (group A).alg.X.Line}
    {T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L}
    {j : AlgebraicClosure k →ₐ[k] ℂ}
local notation "Q" => Fraction.RatRing p (AddMonoid.End (Tors A p a k))
open MRScout MRScout.Tower MRScout.Reduction
namespace Matched
variable {u : Fraction.RatRing p (AddMonoid.End (Tors A p a k))}
    (P : Projection A T j u) (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ)
    {t d : ℕ} (hd : 0 < d) (ctrl : Bounds.Control A T d)
    {s l colors : ℕ} {Λ : Type}
    (D₀ : Data (Coeff.pi p a) s l colors Λ ↥P.direct.lattice ↥P.opposite.lattice)
    (T₀ : Table l Λ) (o : Fin colors) (B : Set (Fin l))
    (stable : ∀ g, ∀ z ∈ D₀.P T₀ o B, P.direct.representation g z ∈ D₀.P T₀ o B)
local notation "I" => workingIndex P.direct (D₀.P T₀ o B) (s+1)
local notation "hi" => working_invariant P.direct (D₀.P T₀ o B) stable φ hc (s+1)
local notation "F" => P.frame φ hc hd ctrl I hi
local notation "C" => P.chart φ hc hd ctrl I hi
local notation "bd" => Balanced.bound A T j φ hc hd ctrl
local notation "b" => Loss.cost p a d + (P.l + (s+1)) + P.l
local notation "op" => Reduction.parameter (Primary.Frame.pairing F) b
local notation "cover" => Primary.Frame.cover F bd
local notation "U" => P.direct.lattice
local notation "W" => P.opposite.lattice
local notation "q₁" => workingReadings P.direct (D₀.P T₀ o B)
  (le_sup_right : multiples ϖ (s+1) (↥U) ≤ D₀.P T₀ o B)
local notation "q₂" => componentReadings P.opposite
local notation "f" => Transfer.quotient C (Primary.Frame.pairing F) b
local notation "Z" => Transfer.lattice q₂ f
local notation "σ" => Transfer.move q₂ f
local notation "back" => Transfer.quotient_back C (Primary.Frame.pairing F) b
local notation "v₂" => Transfer.readings q₂ f back P.opposite.surjective

def target := Z

include φ hc hd ctrl stable in
theorem first_exponent (x : level (I).operator 1) : p • x = 0 :=
  MRScout.Lattice.Slot.killed A T j φ hc F x

theorem at_right (n : ℕ) (y : W) :
    (v₂).value n ((σ) y) = (P.right_digit φ hc hd ctrl I hi n y).val :=
  Transfer.at_move q₂ f n y

theorem at_left (n : ℕ) (x : D₀.P T₀ o B) :
    (q₁).value n x = (I).proj (P.direct.component (n+(s+1)) x.val) := rfl

theorem normalized {e : ℕ} {z : W} (nz : z ∉ multiples ϖ (e+1) (↥W)) :
    Nonempty (Peak (D₀.Q T₀ o B) σ ϖ (b+(s+1)+e)) :=
  peak_at (D₀.Q T₀ o B) σ P.opposite.regular (Z).subtype Subtype.val_injective
    (Transfer.move_val q₂ f) le_sup_right nz

local notation "h₀" => MRScout.Lattice.Slot.killed A T j φ hc F
variable {e : ℕ}
    (H : Peak (D₀.Q T₀ o B) (Transfer.move (componentReadings P.opposite)
      (Transfer.quotient (P.chart φ hc hd ctrl (workingIndex P.direct (D₀.P T₀ o B) (s+1))
        (working_invariant P.direct (D₀.P T₀ o B) stable φ hc (s+1)))
        (P.frame φ hc hd ctrl (workingIndex P.direct (D₀.P T₀ o B) (s+1))
          (working_invariant P.direct (D₀.P T₀ o B) stable φ hc (s+1))).pairing
        (Loss.cost p a d + (P.l+(s+1))+P.l))) (Coeff.pi p a) e)

def result : D₀.Test T₀ o B p :=
  testing cover h₀ q₁ v₂ H

theorem evaluation (x : D₀.P T₀ o B) (y : D₀.Q T₀ o B) :
    let r := result P φ hc hd ctrl D₀ T₀ o B stable H
    r.eval (r.x.val x) (r.y.val y) =
      MRScout.Residue.value cover h₀ ((q₁).cut 1 x) ((v₂).cut 1 (H.divide y)) := rfl

end Matched
end MRField.FinitePair
#print axioms MRField.FinitePair.Matched.at_right
#print axioms MRField.FinitePair.Matched.normalized
#print axioms MRField.FinitePair.Matched.result
#print axioms MRField.FinitePair.Matched.evaluation
