import MRField.Release.QAInterpMatched
import MRField.Release.QAInterpWhole

/-! One constituent across a full sampled rectangle. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6400
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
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
  {I : Type} {label : Character k → Option I}
  {value : Character k → Bool → SAV.GK k → Trace A p t}

  {parts : I → Bool → QADuality.Piece A p t} (rule : LabelRule parts label value m)
variable [NeZero M]
local notation "ls" => panelLists F j ht ref d
local notation "col" => labeledColor F j ht ref E label value n d
include rule

theorem rectangle_whole (R : F.Rectangle M col) :
    ∃ i, Whole F j ht ref E R.data (parts i) n d := by
  let τ := atMarks (patch (tameMarks k) F E R.data) F R.data
  let χ := fun w => F.χ (F.corner R.data w)
  let w₀ : Fin l → Fin M := fun _ => 0
  have same (u v : Fin l → Fin M) : col (F.corner R.data u) = col (F.corner R.data v) :=
    congrArg Prod.snd (R.constant u v)
  obtain ⟨i,hi⟩ := rule.present _ ((F.favorable_iff _).mp (R.full w₀)).2
  have picked (w) : label (χ w) = some i := (congrArg Prod.fst (same w w₀)).trans hi
  refine ⟨i,R.apart,fun u v => congrArg Prod.fst (R.constant u v),
    fun w => rule.active _ _ (picked w),?_⟩
  intro b u v
  have pe (w) : markedLabel label value τ ls n w (χ w) = col (F.corner R.data w) :=
    labeled_patch F j ht ref E label value R.data R.apart n d w
  exact rule.read τ ls (picked u) ((pe u).trans ((same u v).trans (pe v).symm)) b

theorem sample_whole [Finite I] (n d : ℕ) {δ : ℝ}
    (he : 0 < ε) (collision : e.NoCollisions M δ)
    (small : (l : ℝ) * δ <
      (ε / (((Nat.card I + 1) * colorBound A p m n l d : ℕ) : ℝ)) ^ (M^l)) :
    ∃ Y : F.Matrix M, ∃ i, Whole F j ht ref E Y (parts i) n d := by
  obtain ⟨R⟩ := labeled_select F j ht ref E label value n d he collision small
  exact ⟨R.data,rectangle_whole F j ht ref E rule R⟩

end QAInterp
#print axioms QAInterp.rectangle_whole
#print axioms QAInterp.sample_whole
