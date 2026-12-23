import MRField.Release.QAProbeWorkingPairs

/-! For unchanged or enlarged targets with no denominator, integrality
on the entire punctured box follows from the §5 stamp. In general one
enlarged integrality condition covers both old and displaced faces. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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
variable {R : Type} [AddCommGroup R] {L : QAProbe.Native.Working A p t R}
    {B : Transport L} {P : WorkingPair A p t} {n q d M : ℕ}
    {w : PieceCode P.piece (shiftDepth q)} {side : Bool} {S : Shape A m t W}
    {E : ByOption F} {j : Fin l} {ht : t ≤ m} {ref : F.Vertex}
    {Y : F.Matrix M} {u v : Fin l → Fin M} {J' : Finset (Fin l)}

namespace Transport
def Included (B : Transport L) := L.h = 0 ∧ ∀ y, B.embed y ∈ LinearMap.range L.inc

omit [NumberField k] in
theorem included (h : L.h = 0) (dep : B.depth = 0) : B.Included := by
  refine ⟨h,fun y => ?_⟩
  have hy := B.inside_at dep.le y
  rw [pow_zero,one_smul] at hy
  exact hy

omit [NumberField k] in
theorem Included.member (inc : B.Included) (x : B.start.space) :
    ∃ a, B.embed x = (Coeff.pi p t)^L.h • L.inc a := by
  obtain ⟨a,ha⟩ := inc.2 x
  refine ⟨a,?_⟩
  rw [inc.1,pow_zero,one_smul]
  exact ha.symm

theorem of_included (inc : B.Included)
    (T : B.start.Table F j ht E Y u v J' side B.shift n) :
    Nonempty (B.Realization F j ht side E Y u v J' n) := by
  apply B.of_mem F j ht side E Y u v J' T
  intro g H _
  exact inc.member (T.cut.raw g H)

theorem Selected.automatic (sel : B.Selected P w side)
    (inc : B.Included) (reserve : exceptions A p ⊆ s.S) (ok : NormalOptions F ht E)
    (stamp : P.Punctured F j ht ref E Y u v J' n d) :
    Nonempty (B.Realization F j ht side E Y u v J' n) :=
  of_included inc (sel.table reserve ok stamp).some

end Transport

namespace Sheets
variable {T : Sheets S}
def Included (T : Sheets S) := T.left.Included ∧ T.right.Included

theorem Selected.automatic (sel : T.Selected P w)
    (inc : T.Included) (reserve : exceptions A p ⊆ s.S) (ok : NormalOptions F S.ht E)
    (stamp : P.Punctured F S.z S.ht ref E Y u v J' n d) :
    Nonempty (T.Pair F E Y u v J' n) :=
  ⟨⟨(sel.1.automatic inc.1 reserve ok stamp).some,
     (sel.2.automatic inc.2 reserve ok stamp).some⟩⟩

theorem Selected.integrable (sel : T.Selected P w)
    (inc : T.Included) (reserve : exceptions A p ⊆ s.S) (ok : NormalOptions F S.ht E)
    (stamp : P.Punctured F S.z S.ht ref E Y u v J' n d) :
    T.Integrable F Y u v J' :=
  (sel.automatic inc reserve ok stamp).some.integrable

theorem Integrable.restrict {D : Finset (Fin l)}
    (fit : T.Integrable F Y u v J') (le : D ⊆ J') :
    T.Integrable F Y u v D :=
  fun H hh => fit H (Finset.ssubset_of_ssubset_of_subset hh (insert_subset_insert S.z le))

theorem Integrable.old (fit : T.Integrable F Y u v (insert S.o W.J)) :
    T.Integrable F Y u v W.J :=
  fit.restrict (subset_insert _ _)

def Integrable.enlargement (fit : T.Integrable F Y u v (insert S.o W.J))
    (apart : ∀ i, Function.Injective (F.prime ∘ Y i)) (other : v S.o ≠ u S.o) :
    T.Enlargement F (F.corner Y u) (F.corner Y v) :=
  ⟨F.corner Y v,fun _ _ => rfl,fun e => other (apart S.o e),fit.extra⟩

end Sheets
end QAProbe.Native
#print axioms QAProbe.Native.Transport.included
#print axioms QAProbe.Native.Transport.Included.member
#print axioms QAProbe.Native.Transport.of_included
#print axioms QAProbe.Native.Transport.Selected.automatic
#print axioms QAProbe.Native.Sheets.Selected.automatic
#print axioms QAProbe.Native.Sheets.Selected.integrable
#print axioms QAProbe.Native.Sheets.Integrable.restrict
#print axioms QAProbe.Native.Sheets.Integrable.old
#print axioms QAProbe.Native.Sheets.Integrable.enlargement
