import MRField.Release.QAProbeWorkingLaws
import MRField.Release.QAProbeWorkingFit
import MRField.Release.QAProbeWorkingReserve
import MRField.Release.QAProbeRelabel

/-! The archived rows of a separated three-column sample. One
enlarged face per alternative suffices for the two shifts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 330000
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

open MRScout MRScout.Tower MRScout.Reduction MRScout.Scalar QACorner
open Inflation MRChecks.Interpolation
namespace Sheets
variable {S : Shape A m t W} (T : Sheets S) (R : S.Form) (F : r.Panel e.event)
    (E : ByOption F) {M : ℕ} (Y : F.Matrix M) (cols : Fin 3 → F.Vertex)
    (u : Fin l → Fin M) (n q : ℕ)

structure Triple : Prop where
  odd : Odd p
  reserve : badPlaces A p ⊆ s.S
  marks : NormalOptions F S.ht E
  positive : S.sign = true
  apart : ∀ i, Function.Injective (F.prime ∘ Y i)
  sep : Apart F W cols
  listed : ∀ b i, ∃ w, cols b i = Y i w
  anchor : F.corner Y u = cols 0
  depth : recordingDepth l q ≤ n
  bound : T.Bounds q
  norm : ∀ i, i = S.z ∨ endsAt W.s.l i ∨ endsAt W.s.r i → T.Normal F E n q (cols 0) i

structure Old (d : Boxes W) where
  v : Fin l → Fin M
  same : ∀ j ∈ W.J, F.corner Y v j = alternative F W cols d j
  pair : T.Pair F E Y u v W.J n
  extra : T.Enlargement F (F.corner Y u) (F.corner Y v)
  actions : S.Actions R F Y u v
  retained : pair.Retained actions

variable {T R F E Y cols u n q}
local notation "D" => T.design F E

theorem marks_same (T : Sheets S) (E : ByOption F) (cols : Fin 3 → F.Vertex) :
    (T.design F E).mark cols = (S.design F E).mark cols := by
  funext a i
  simp only [Design.mark,design,Shape.design]

theorem Pair.submit {d : Boxes W} {v : Fin l → Fin M}
    (B : T.Pair F E Y u v W.J n) (actions : S.Actions R F Y u v)
    (H : T.Triple F E Y cols u n q)
    (same : ∀ j ∈ W.J, F.corner Y v j = alternative F W cols d j)
    (src : B.Source actions) : Nonempty ((D).Row cols d) := by
  let Q := B.box actions src
  refine Design.submit («D» := (D)) (cols := cols) Q d H.anchor same ?_ ?_ ?_
  · rw [T.marks_same E cols]
    exact B.left actions cols d H.anchor same H.positive H.marks H.sep H.reserve
  · rw [T.marks_same E cols]
    exact B.right actions cols d H.anchor same H.positive H.marks H.sep H.reserve
  rw [T.marks_same E cols]
  exact B.ends cols H.anchor H.apart H.depth H.bound H.listed (fun i h => H.norm i (.inr h))

theorem Old.submit {d : Boxes W} (B : T.Old R F E Y cols u n d)
    (H : T.Triple F E Y cols u n q) : Nonempty ((D).Row cols d) := by
  have hz := H.norm S.z (.inl rfl)
  rw [← H.anchor] at hz
  have src := B.pair.source_of_shift B.actions H.reserve H.marks H.apart H.depth H.bound hz
    B.extra H.odd B.retained
  exact B.pair.submit B.actions H B.same src

namespace Triple
variable (H : T.Triple F E Y cols u n q) (old : ∀ d, Nonempty (T.Old R F E Y cols u n d))
include H old

theorem eligible : (D).eligible cols := fun d => (old d).some.submit H

theorem valid : (D).batch.Valid ((D).index cols (H.eligible old)) :=
  (D).valid _

theorem carried [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W] (hi : i ≠ 0) :
    ∃ Q : ((D).batch.data ((D).index cols (H.eligible old))).Carried F (D).batch.catalogue
        (Archive.precision W) 3, Q.vertices = cols :=
  (D).marked hi _

end Triple

variable {d : ℕ} {P : WorkingPair A p t} {w : PieceCode P.piece (shiftDepth q)}
    {ref : F.Vertex}

theorem Selected.triple (sel : T.Selected P w)
    (box : P.Box F S.z S.ht ref E Y n d)
    (odd : Odd p) (reserve : exceptions A p ⊆ s.S) (marks : NormalOptions F S.ht E)
    (positive : S.sign = true) (sep : Apart F W cols)
    (listed : ∀ b i, ∃ w, cols b i = Y i w) (anchor : F.corner Y u = cols 0)
    (depth : recordingDepth l q ≤ n) (bound : T.Bounds q)
    (norm : ∀ i, i = S.z ∨ endsAt W.s.l i ∨ endsAt W.s.r i →
      P.direction F E n (shiftDepth q) (cols 0) i = w) : T.Triple F E Y cols u n q :=
  ⟨odd,(reserve_sub A p).trans reserve,marks,positive,box.apart,sep,listed,anchor,depth,bound,
    fun j h => sel.normal (norm j h)⟩

theorem Selected.old (sel : T.Selected P w)
    (reserve : exceptions A p ⊆ s.S) (marks : NormalOptions F S.ht E)
    {v : Fin l → Fin M} {b : Boxes W}
    (stamp : P.Punctured F S.z S.ht ref E Y u v W.J n d)
    (same : ∀ i ∈ W.J, F.corner Y v i = alternative F W cols b i)
    (other : v S.o ≠ u S.o) (fit : T.Integrable F Y u v (insert S.o W.J))
    (actions : S.Actions R F Y u v)
    (retained : ∀ B : T.Pair F E Y u v W.J n, B.Retained actions) :
    Nonempty (T.Old R F E Y cols u n b) := by
  obtain ⟨B⟩ := sel.realize reserve marks stamp fit.old
  exact ⟨⟨v,same,B,fit.enlargement stamp.apart other,actions,retained B⟩⟩

end Sheets
end QAProbe.Native
#print axioms QAProbe.Native.Sheets.marks_same
#print axioms QAProbe.Native.Sheets.Pair.submit
#print axioms QAProbe.Native.Sheets.Old.submit
#print axioms QAProbe.Native.Sheets.Triple.eligible
#print axioms QAProbe.Native.Sheets.Triple.valid
#print axioms QAProbe.Native.Sheets.Triple.carried
#print axioms QAProbe.Native.Sheets.Selected.triple
#print axioms QAProbe.Native.Sheets.Selected.old
