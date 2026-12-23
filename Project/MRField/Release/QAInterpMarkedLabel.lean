import MRField.Release.QAInterpPieceTable

/-! The marked readings of a single label, with the two evaluation lists fixed before sampling. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400
namespace QAInterp
open MRField MRField.Sampling MRField.Orbit MRChecks.Power
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k)

variable {A} {p m t l M n d : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (E : ByOption F)
  {I : Type} (label : Character k → Option I)
  (value : Character k → Bool → SAV.GK k → Trace A p t)

def markedLabel (τ : Fin l → Fin M → SAV.GK k) (lists : Bool → Fin d → SAV.GK k)
    (n : ℕ) (w : Fin l → Fin M) (χ : Character k) : Option I × Paired A p t n l d :=
  (label χ,fun b => color (Coeff.pi p t) τ (lists b) n w (value χ b))

variable {F j ht ref E label value} {Y : F.Matrix M} {u v : Fin l → Fin M}
    {J' : Finset (Fin l)}
    (L : LabeledFaces F j ht ref E label value Y u v J' n d)
local notation "G₀" => matrixGrid F j ht Y
local notation "D" => insert j J'
local notation "τ" => atMarks (patch (tameMarks k) F E Y) F Y
local notation "lists" => panelLists F j ht ref d
local notation "Z" => fun S => F.corner Y (vertex u v S)
local notation "col" => labeledColor F j ht ref E label value n d
local notation "mk" => markedLabel label value τ lists n
include L

theorem LabeledFaces.same (S : Finset (Fin l)) (hs : S ⊂ D) :
    F.color (Z S) = F.color (Z ∅) := congrArg Prod.fst (L.mono S hs)

theorem LabeledFaces.equal (S : Finset (Fin l)) (hs : S ⊂ D) :
    col (Z S) = col (Z ∅) := congrArg Prod.snd (L.mono S hs)

theorem LabeledFaces.recorded (H : Finset (Fin l)) (hh : H ⊂ D)
    (S : Finset (Fin l)) (hs : S ⊆ H) (T : Finset (Fin l)) (ht' : T ⊆ H) :
    mk (vertex u v S) ((G₀).χ (vertex u v S)) = mk (vertex u v T) ((G₀).χ (vertex u v T)) :=
  (labeled_patch F j ht ref E label value Y L.apart n d (vertex u v S)).trans
    ((L.equal S (Finset.ssubset_of_subset_of_ssubset hs hh)).trans
      ((L.equal T (Finset.ssubset_of_subset_of_ssubset ht' hh)).symm.trans
        (labeled_patch F j ht ref E label value Y L.apart n d (vertex u v T)).symm))

end QAInterp
#print axioms QAInterp.LabeledFaces.same
#print axioms QAInterp.LabeledFaces.equal
#print axioms QAInterp.LabeledFaces.recorded
