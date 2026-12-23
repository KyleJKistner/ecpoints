import MRField.Release.QAProbeLedgerScale
import MRField.Release.QAInterpNativeAdjustment

/-! The §6 adjustment for a carried ledger column. Its normalized
polynomial is the very polynomial used for the registered readings. -/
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
variable {P ρ F side c₀ B} {C₀ : Lift P ρ}
open MRScout.Lattice SAV
namespace Carried
variable {M n : ℕ} {j : Fin l} {ht : t ≤ m} {E : ByOption F} {Y : F.Matrix M}
    {u v : Fin l → Fin M} {J' : Finset (Fin l)}
    {T : ScaledTable F j ht E Y u v J' side P c₀ B n}
    (Z : C₀.Carried T)
    {α : DiscreteAction (SAV.GK k) C₀.M}
    (D : C₀.ScaleAt (atVertex (matrixGrid F j ht Y) u v side (insert j J'))
      (QACorner.Grid.lc (matrixGrid F j ht Y) u v side (insert j J')) α)

local notation "G₀" => matrixGrid F j ht Y
local notation "η" => atVertex G₀ u v side
local notation "lc" => QACorner.Grid.lc G₀ u v side
local notation "I₀" => insert j J'
local notation "H" => Lift.pushed_trace C₀ T

include Z in
theorem adjustment :
    QACorner.Grid.Adjustment (H).interpolant α D.map C₀.q (D.d+C₀.exponent) :=
  Z.realization.adjustment H D.full D.sep D.carry D.retract

theorem identified : (Z.adjustment D).division.facets = Z.Z :=
  Z.realization.adjusted H D.full D.sep (Z.adjustment D) (fun _ _ => rfl) D.retract

theorem profile :
    QACorner.Profile A η (lc I₀) (lc ∅) Z.Z D.map C₀.q := by
  have h := (Z.adjustment D).profile
  rw [Z.identified D] at h
  exact h

include D in
theorem off_test : QACorner.OffTest A η Z.Z := by
  have h := (Z.adjustment D).off
  rw [Z.identified D] at h
  exact h

end Carried
end Lift
end QAProbe.Ledger
#print axioms QAProbe.Ledger.Lift.Carried.adjustment
#print axioms QAProbe.Ledger.Lift.Carried.identified
#print axioms QAProbe.Ledger.Lift.Carried.profile
#print axioms QAProbe.Ledger.Lift.Carried.off_test
