import MRField.Release.QAProbeWorkingDesign

/-! Proper tables for a pair of selected columns. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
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

namespace Sheets
variable {S : Shape A m t W} (T : Sheets S)
    (F : r.Panel e.event) (E : ByOption F) (u v : F.Vertex)
    {M n q d : ℕ}

local notation "D" => T.design F E

variable (Y₀ : F.Matrix M) (a₀ b₀ : Fin l → Fin M) (J' : Finset (Fin l))

structure Pair (n : ℕ) where
  x : T.left.Realization F S.z S.ht S.sign E Y₀ a₀ b₀ J' n
  y : T.right.Realization F S.z S.ht (!S.sign) E Y₀ a₀ b₀ J' n

local notation "u₀" => F.corner Y₀ a₀
local notation "v₀" => F.corner Y₀ b₀

def Integrable : Prop :=
  ∀ H ⊂ insert S.z J', T.Fits F u₀ v₀ H

variable {T F E Y₀ a₀ b₀ J'} {P : WorkingPair A p t} {w : PieceCode P.piece (shiftDepth q)}
    {ref : F.Vertex}

theorem Selected.normal (sel : T.Selected P w) {u : F.Vertex} {a : Fin l}
    (hw : P.direction F E n (shiftDepth q) u a = w) :
    T.Normal F E n q u a :=
  ⟨sel.1.normal hw,sel.2.normal hw⟩

theorem Selected.realize (sel : T.Selected P w)
    (reserve : exceptions A p ⊆ s.S) (ok : NormalOptions F S.ht E)
    (stamp : P.Punctured F S.z S.ht ref E Y₀ a₀ b₀ J' n d)
    (fit : T.Integrable F Y₀ a₀ b₀ J') : Nonempty (T.Pair F E Y₀ a₀ b₀ J' n) := by
  obtain ⟨x⟩ := sel.1.realize reserve ok stamp (fun H h => (fit H h).1)
  obtain ⟨y⟩ := sel.2.realize reserve ok stamp (fun H h => (fit H h).2)
  exact ⟨⟨x,y⟩⟩

theorem Pair.integrable (B : T.Pair F E Y₀ a₀ b₀ J' n) :
    T.Integrable F Y₀ a₀ b₀ J' :=
  fun H h => ⟨B.x.fit H h,B.y.fit H h⟩

theorem Integrable.extra (fit : T.Integrable F Y₀ a₀ b₀ (insert S.o W.J)) :
    T.Extra F u₀ v₀ := by
  intro I hi
  exact fit _ (Shape.proper (j := S.z) (J := insert S.o W.J)
    (fun h => (mem_insert.mp h).elim S.diff S.z_out) (insert_subset_insert S.o hi))

def Integrable.enlarge (fit : T.Integrable F Y₀ a₀ b₀ (insert S.o W.J))
    (same : ∀ i ∈ W.J, (v₀) i = v i)
    (other : F.prime ((v₀) S.o) ≠ F.prime ((u₀) S.o)) : T.Enlargement F u₀ v :=
  ⟨v₀,same,other,fit.extra⟩

theorem Pair.normalized (B : T.Pair F E Y₀ a₀ b₀ W.J n)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y₀ i)) (depth : recordingDepth l q ≤ n)
    (bound : T.Bounds q) (a : Fin l) (norm : T.Normal F E n q u₀ a)
    (b : Fin M) (I : Finset (Fin l)) (hi : I ⊆ W.J) :
    (D).val u₀ v₀ (Arch.group k (optionMark F E Y₀ a b)) I = 0 :=
  Prod.ext (B.x.normalized apart depth bound.lb bound.lh a norm.1 b I hi)
    (B.y.normalized apart depth bound.rb bound.rh a norm.2 b I hi)

end Sheets
end QAProbe.Native
#print axioms QAProbe.Native.Sheets.Selected.normal
#print axioms QAProbe.Native.Sheets.Selected.realize
#print axioms QAProbe.Native.Sheets.Pair.integrable
#print axioms QAProbe.Native.Sheets.Integrable.extra
#print axioms QAProbe.Native.Sheets.Integrable.enlarge
#print axioms QAProbe.Native.Sheets.Pair.normalized
