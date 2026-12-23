import MRField.Release.QAProbeTransportNorm
import MRField.Release.QAProbeWorkingChange
import MRField.Release.QAInterpWorkingCodes

/-! Use the §5 working lattices and their finite shift code. A
punctured stamp supplies the integral table without an upper vertex. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000
namespace QAProbe.Native
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

open Panel
local notation "G₀" => GK (Arch.number k)

open MRChecks.Power MRChecks.Raw
open MRField.Orbit MRScout.Tower
attribute [local instance 5000] pieceAdd pieceModule

open MRChecks.Interpolation

structure Initial (A : SAV.AbVar k) (p t : ℕ) [Fact p.Prime] where
  piece : QADuality.Piece A p t
  lat : QAInterp.Working piece
  shift : lat.space

namespace Transport
variable {R : Type} [AddCommGroup R] {L : QAProbe.Native.Working A p t R}
    (B : Transport L) (P : WorkingPair A p t) {q n d M : ℕ}
    (w : PieceCode P.piece (shiftDepth q)) (side : Bool)
local notation "π" => Coeff.pi p t

def Selected : Prop :=
  (⟨P.piece side,P.lat side,P.shift w side⟩ : Initial A p t) =
    ⟨L.P,B.start,B.shift⟩

theorem cleared_selected (Q : QAInterp.Working (P.piece side))
    (ξ : level Q.index.operator 1 ≃+ R) (offset scale depth : ℕ)
    (le : ∀ z : (P.lat side).space, π ^ (depth+offset) • z.val ∈ Q.space) :
    (cleared (P.lat side) Q (P.shift w side) ξ offset scale depth le).Selected P w side := rfl

variable {B P w side} {E : ByOption F} {j : Fin l} {ht : t ≤ m} {ref : F.Vertex}
    {Y : F.Matrix M} {u v : Fin l → Fin M} {J' : Finset (Fin l)}

namespace Selected
variable (sel : B.Selected P w side)
include sel

theorem normal {a : Fin l} {z : F.Vertex}
    (hw : P.direction F E n (shiftDepth q) z a = w) : B.Normal F E side n q z a := by
  let cond (X : Initial A p t) := X.shift = multiplier p t side •
    QAInterp.representative (truncate (shiftDepth q)
      (Submodule.Quotient.mk (X.lat.value m side (F.χ z)
        ((E a (z a)).τ (F.prime (z a)))) : Dig π n (↥X.lat.space)))
  apply Eq.mp (congrArg cond sel)
  subst w
  exact P.shift_code _ _ _ _ _ _

theorem table (reserve : exceptions A p ⊆ s.S) (ok : NormalOptions F ht E)
    (stamp : P.Punctured F j ht ref E Y u v J' n d) :
    Nonempty (B.start.Table F j ht E Y u v J' side B.shift n) := by
  let cond (X : Initial A p t) := Nonempty (X.lat.Table F j ht E Y u v J' side X.shift n)
  apply Eq.mp (congrArg cond sel)
  exact stamp.table reserve ok side _

theorem realize (reserve : exceptions A p ⊆ s.S) (ok : NormalOptions F ht E)
    (stamp : P.Punctured F j ht ref E Y u v J' n d)
    (fit : ∀ H ⊂ insert j J', (B.column F j ht side).Fits (F.corner Y u) (F.corner Y v) H) :
    Nonempty (B.Realization F j ht side E Y u v J' n) := by
  obtain ⟨T⟩ := sel.table reserve ok stamp
  exact B.of_fit F j ht side E Y u v J' T fit

end Selected
end Transport
end QAProbe.Native
#print axioms QAProbe.Native.Transport.cleared_selected
#print axioms QAProbe.Native.Transport.Selected.normal
#print axioms QAProbe.Native.Transport.Selected.table
#print axioms QAProbe.Native.Transport.Selected.realize
