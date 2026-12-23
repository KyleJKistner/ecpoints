import MRField.Release.QAProbeLedgerLocal
import MRField.Release.QAProbeLedgerZero
import MRField.Release.QAInterpRelativeBounds

/-! The marked bounds on the actual polynomial from the chosen shift,
the relative depth of its ambient lattice and the precision budget. -/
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
local notation "g₀" => optionMark F E Y j (u j)
local notation "g₁" => optionMark F E Y j (v j)
variable {q : ℕ}
    (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (prec : l + q ≤ n)
    (pay : C₀.Budget q) (many : J'.Nonempty)
    (norm : selected F P side c₀ B E n q (F.corner Y u) j)

include apart prec pay many norm

theorem bounds : QACorner.Grid.MarkBounds (Z.adjustment D) g₀ g₁ :=
  QAInterp.Cut.Marked.relative_bounds
    (cut_marked T apart j (u j)) (cut_marked T apart j (v j))
    C₀.up P.lattice.subtype C₀.toLat.space.subtype (Z.adjustment D) many rfl rfl
    C₀.paid D.retract (Lift.Budget.recorded C₀ pay prec J') pay (by omega : q ≤ n) norm

include D in
theorem tests (o e' : QACorner.Point) (a₀ : QACorner.Point.group k o)
    (a₁ : QACorner.Point.group k e')
    (h₀ : g₀ = QACorner.Point.map k o a₀) (h₁ : g₁ = QACorner.Point.map k e' a₁)
    (same : QACorner.VariesAt j J' η o j)
    (ok₀ : QACorner.Good.sound A p o.1) (ok₁ : QACorner.Good.sound A p e'.1)
    (hi₀ : a₀.val ∈ inertia o.1.val) (hi₁ : a₁.val ∈ inertia e'.1.val) :
    Z.Z.OldSilent (QACorner.Point.map k o a₀) ∧
    MRChecks.Interpolation.eval π (Z.Z.raw (QACorner.Point.map k e' a₁)) {j} ∈
      multiples π 2 C₀.toLat.space := by
  have h := Z.bounds D apart prec pay many norm
  rw [h₀,h₁] at h
  have t := QACorner.Grid.MarkBounds.tests (Z.adjustment D) o e' a₀ a₁
    many same ok₀ ok₁ hi₀ hi₁ h
  rw [Z.identified D] at t
  exact t

end Carried
end Lift
end QAProbe.Ledger
#print axioms QAProbe.Ledger.Lift.Carried.bounds
#print axioms QAProbe.Ledger.Lift.Carried.tests
