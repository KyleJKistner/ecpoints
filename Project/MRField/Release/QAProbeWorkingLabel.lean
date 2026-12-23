import MRField.Release.QAProbeWorkingExact

/-! The common §5 label and the singleton color determine the two
active constituents, their size tests and the normalized shifts. A
matrix only needs the records on its proper vertices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 6200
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
variable {S : Shape A m t W} {T : Sheets S}
    (P : WorkingPair A p t) (F : r.Panel e.event) (j : Fin l)
    (ht : t ≤ m) (ref : F.Vertex) (E : ByOption F) (seed : F.Vertex)
    (n d : ℕ) {q M : ℕ} {Y : F.Matrix M}
    {u v : Fin l → Fin M} {J' : Finset (Fin l)}

def SameColor (x : F.Vertex) : Prop :=
  P.Usable m d (F.χ x) ∧
    F.record (P.paint F j ht ref E n d) x = F.record (P.paint F j ht ref E n d) seed

variable {P F j ht ref E seed n d}

theorem sameColor_of_label {I : Type} (B : I → WorkingPair A p t)
    (extra : I → Character k → Prop) {a : I}
    {x : F.Vertex} (chosen : WorkingPair.label B extra m d (F.χ seed) = some a)
    (eq : F.record (WorkingPair.recordColor F j ht ref E B extra n d) x =
          F.record (WorkingPair.recordColor F j ht ref E B extra n d) seed) :
    SameColor (B a) F j ht ref E seed n d x ∧ extra a (F.χ x) := by
  obtain ⟨lab,paint⟩ := WorkingPair.recover F j ht ref E B extra chosen eq
  obtain ⟨good,rest⟩ := WorkingPair.label_spec B extra lab
  exact ⟨⟨good,paint⟩,rest⟩

theorem SameColor.direction {x : F.Vertex} (same : SameColor P F j ht ref E seed n d x)
    (q : ℕ) (i : Fin l) :
    P.direction F E n q x i = P.direction F E n q seed i :=
  P.paint_code F j ht ref E (congrArg Prod.snd same.2) q i

theorem SameColor.normal {x : F.Vertex} (same : SameColor P F S.z S.ht ref E seed n d x)
    {w : PieceCode P.piece (shiftDepth q)} (sel : T.Selected P w)
    {i : Fin l} (e : P.direction F E n (shiftDepth q) seed i = w) :
    T.Normal F E n q x i :=
  sel.normal ((same.direction _ i).trans e)

theorem depth_card (n : ℕ) (depth : recordingDepth l q ≤ n) (H : Finset (Fin l)) : #H ≤ n := by
  have h : #H ≤ l := (card_le_univ _).trans (Fintype.card_fin l).le
  unfold recordingDepth at depth
  omega

theorem punctured (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (out : j ∉ J') (depth : recordingDepth l q ≤ n)
    (same : ∀ H ⊂ insert j J', SameColor P F j ht ref E seed n d
      (F.corner Y (QAInterp.vertex u v H))) :
    P.Punctured F j ht ref E Y u v J' n d := by
  have h₀ := same ∅ (Shape.proper out (empty_subset J'))
  exact ⟨apart,out,depth_card n depth _,h₀.1.2, fun H h => (same H h).1.1,
    fun H h => (same H h).2.trans h₀.2.symm⟩

end QAProbe.Native
#print axioms QAProbe.Native.sameColor_of_label
#print axioms QAProbe.Native.SameColor.direction
#print axioms QAProbe.Native.SameColor.normal
#print axioms QAProbe.Native.depth_card
#print axioms QAProbe.Native.punctured
