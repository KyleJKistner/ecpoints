import MRField.Release.QAProbeLedgerTrace
import MRField.Release.QAInterpWorkingTorsion
import MRField.Release.QAInterpDirectProfile

/-! Data of the scale on the already fixed tower at a character.
The projection identity is stated on the target lattice itself. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 8200
namespace QAProbe.Ledger
open MRField MRField.Sampling MRField.Phase QAInterp MRField.ChangeLattice
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical
open QAProbe.Native QAProbe.Panel MRChecks.Power
attribute [local instance 5000] pieceAdd pieceModule

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event) {Λ : Type} {W : Plan p l Λ}

local notation "π" => Coeff.pi p t
variable (P : QADuality.Piece A p t) (side : Bool) (c₀ : P.lattice) (B : ℕ)
    {R : Type} [AddCommGroup R] [Module (ZMod p) R]
    {L : Submodule (Coeff.O p t) ↥P.lattice}
    (ρ : MRChecks.Generators.Reduction (p := p) (Coeff.pi p t) L R)

open MRScout MRScout.Tower MRScout.Scalar MRField.Orbit
namespace Lift
variable {P ρ F side c₀ B} (C₀ : Lift P ρ)

open MRScout.Lattice SAV
variable (φ : SAV.GK k →* Indices p t) (hc : IsLocallyConstant φ)
    (α : DiscreteAction (SAV.GK k) C₀.M)

structure ScaleAt where
  d : ℕ
  map : Scale (Primary.operator p (Change.D A p t k)) C₀.δ d
  carry : Carries map (Primary.action p (Change.model A φ hc)) α
  full : C₀.q.Complete
  sep : C₀.q.Separates
  retract : ∀ y : C₀.toLat.space,
    QACorner.Readings.project (QACorner.Grid.trace A p t) C₀.q
      (ramified p t (pointAction A k) φ hc) map full sep (P.lattice.subtype y.val) =
      (Coeff.pi p t)^d • y

def Budget (q : ℕ) : Prop := C₀.exponent + 1 + C₀.loss ≤ q

theorem Budget.recorded {q n : ℕ} (pay : C₀.Budget q) (prec : l+q ≤ n) (J' : Finset (Fin l)) :
    C₀.exponent + #J' + C₀.loss ≤ n := by
  have size : #J' ≤ l := by simpa using card_le_univ J'
  unfold Budget at pay
  omega

end Lift
end QAProbe.Ledger
#print axioms QAProbe.Ledger.Lift.ScaleAt.mk
#print axioms QAProbe.Ledger.Lift.Budget
#print axioms QAProbe.Ledger.Lift.Budget.recorded
