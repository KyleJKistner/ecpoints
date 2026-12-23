import MRField.Release.QAInterpPieceTable

/-! A single constituent and two signs across a whole separated rectangle. -/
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

structure Whole (n d : ℕ) : Prop where
  apart : ∀ i, Function.Injective (F.prime ∘ Y i)
  same : ∀ u v, F.color (F.corner Y u) = F.color (F.corner Y v)
  active : ∀ w b, (P b).Active m b (χ₀ w)
  readings : ∀ b u v,
    color π τ (panelLists F j ht ref d b) n u ((P b).value m b (χ₀ u)) =
    color π τ (panelLists F j ht ref d b) n v ((P b).value m b (χ₀ v))

namespace Whole
variable {F j ht ref E Y P}
    (R : Whole F j ht ref E Y P n d)
    (odd : Odd p) (reserve : exceptions A p ⊆ s.S)
    (bound : ComparisonBound F j ht d) (ok : NormalOptions F ht E)
    (u v : Fin l → Fin M) (side : Bool) (c₀ : (P side).lattice)
local notation "X" => QADuality.Piece.values (P side) side G₀ u v
include R

theorem mono (H : Finset (Fin l)) :
    QAInterp.Mono π τ (panelLists F j ht ref d side) u v H X n :=
  fun _ _ _ _ => R.readings side _ _

include odd reserve bound ok

theorem table (J' : Finset (Fin l)) (out : j ∉ J') (prec : #(insert j J') ≤ n) :
    Nonempty (PieceTable F j ht E Y u v J' side (P side) c₀ n) :=
  piece_cut F j ht E Y u v J' side (P side) c₀ ref odd reserve bound ok R.apart out prec
    (fun S _ => R.active (vertex u v S) side) (fun H _ => R.mono u v side H)

/-- On a complete selected rectangle the normalized polynomial exists
also at the top. The base and varied coordinates are arbitrary and disjoint. -/
theorem integral (B H : Finset (Fin l)) (prec : #(B ∪ H) ≤ n) (dis : Disjoint B H) :
    let x := shifted G₀ u v (actSign p t side) (P side).representation X c₀
    ∃ y : Finset (Fin l) → SAV.GK k → (P side).lattice, ∀ S ⊆ H,
      diff x B S = π^#S • y S ∧ eval π y S = x (B ∪ S) := by
  obtain ⟨quiet,lists⟩ := prepared F j ht ref E Y odd reserve bound ok
  let ψ := fixedAction F j ht ref side
  let D := support D₀ F
  let I := awayTests D₀ F
  exact face_poly G₀ u v (actSign p t side) (P side).representation
    ((P side).localTests D ψ) I τ (panelLists F j ht ref d side) (B ∪ H) X
    (P side).regular ((P side).detects D ψ I (lists side)) prec (R.mono u v side _)
    (fun S _ => (P side).good side G₀ u v D ψ I τ S (R.active (vertex u v S) side)
      (panel_local D₀ F j ht ref side quiet Y R.apart u v S)) c₀ B H (Finset.Subset.refl _) dis

end Whole
end QAInterp
#print axioms QAInterp.Whole.mono
#print axioms QAInterp.Whole.table
#print axioms QAInterp.Whole.integral
