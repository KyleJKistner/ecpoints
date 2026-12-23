import MRField.Release.QAInterpSampled
import MRField.Release.QAInterpTestMarks

/-! Finite simultaneous choices of the normalizing shifts in the two different lattices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8600
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (E : ByOption F)
  (Y : F.Matrix M)  (P : Bool → QADuality.Piece A p t)
local notation "π" => Coeff.pi p t
local notation "G₀" => matrixGrid F j ht Y
local notation "D₀" => patch (tameMarks k) F E Y
local notation "τ" => atMarks D₀ F Y
local notation "χ₀" => fun w => F.χ (F.corner Y w)

abbrev PieceCode (q : ℕ) := (b : Bool) → Dig π q (P b).lattice

def pieceShift {q : ℕ} (w : PieceCode P q) (b : Bool) : (P b).lattice :=
  multiplier p t b • representative (w b)

def embedCode (q : ℕ) (w : PieceCode P q) : ShiftCode π q (Trace A p t) :=
  fun b => (P b).digitMap q (w b)

omit [NumberField k] in
theorem embedCode_injective (q : ℕ) : Function.Injective (embedCode P q) :=
  fun _ _ e => funext fun b => (P b).digit_injective q (congrFun e b)

theorem pieceCode_finite (q : ℕ) : Finite (PieceCode P q) := by
  have := finite_one A p t
  have := codes_finite (T := Trace A p t) π q
  exact Finite.of_injective _ (embedCode_injective P q)

theorem pieceCode_bound (q : ℕ) :
    Nat.card (PieceCode P q) ≤ (Nat.card (MRField.killed p (Geom A)) ^ q)^2 := by
  have := finite_one A p t
  have := codes_finite (T := Trace A p t) π q
  refine (Nat.card_le_card_of_injective _ (embedCode_injective P q)).trans ?_
  unfold ShiftCode
  rw [Nat.card_fun,show Nat.card Bool = 2 by simp]
  exact Nat.pow_le_pow_left (digits_bound A p t q) _

theorem pieceShift_finite (q : ℕ) :
    (Set.range (pieceShift P (q := q))).Finite := by
  have := pieceCode_finite P q
  exact Set.finite_range _

def directionCode (n q : ℕ) (w : Fin l → Fin M) (i : Fin l) : PieceCode P q :=
  fun b => truncate q (Submodule.Quotient.mk
    ((P b).value m b (χ₀ w) (τ i (w i))) : Dig π n (P b).lattice)

namespace Whole
variable {F j ht ref E Y P} (R : Whole F j ht ref E Y P n d)
    (u v w : Fin l → Fin M) (i : Fin l) (e₀ : ℕ)
include R

theorem same_code (q : ℕ) :
    directionCode F E Y P n q u i = directionCode F E Y P n q v i := by
  funext b
  exact congrArg (truncate q) (congrFun (congrArg Prod.fst (R.readings b u v)) i)

theorem normalized_shift (b : Bool) :
    pieceShift P (directionCode F E Y P n (shiftDepth e₀) w i) b =
    multiplier p t b • representative (truncate (shiftDepth e₀)
      (Submodule.Quotient.mk ((P b).values b G₀ u v ∅ (τ i (u i))) : Dig π n (P b).lattice)) := by
  rw [R.same_code w u i]
  have he : vertex u v ∅ = u := funext fun a => by simp [vertex]
  rw [QADuality.Piece.values,he]
  rfl

end Whole
end QAInterp
#print axioms QAInterp.embedCode_injective
#print axioms QAInterp.pieceCode_finite
#print axioms QAInterp.pieceCode_bound
#print axioms QAInterp.pieceShift_finite
#print axioms QAInterp.Whole.same_code
#print axioms QAInterp.Whole.normalized_shift
