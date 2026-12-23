import MRField.WindowPanel
import MRField.SampleFits
import MRField.SeenStage
import MRField.ProperWindow

/-! # A joint marking of the real windows with traces at the chosen primes -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10500
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m t d l cap colors q n r R : ℕ} [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {A : Type} {c : Atom (Arch.number k) (p^(m+1)) → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {V : SAV.AbVar k}


namespace Series.Window
open Arrays ChangeLattice QAInterp
attribute [local instance 5000] pieceAdd pieceModule
variable (W : Window s c (fun χ => atLayer V p t (m+1) χ ∧ Ambient.limited V p t (m+1) B R χ)
    (Change.obstacles V p t (m+1)) a b J ε p d (shadeCount V p q) l cap)
    (he : 0 < ε) (hn : 1 < p^(m+1))
    (menu : ℕ → Fin W.count → Menu L (p^(m+1))) (ht : t ≤ m)
    {I : Type} (P : I → Bool → QADuality.Piece V p t)
    (label : Character k → Option I) (value : Character k → Bool → SAV.GK k → QAInterp.Trace V p t)

local notation "X" => W.series he hn menu
local notation "G₀" => Fin W.count
local notation "Φ" => Ink V p m t W.count n R q I
local notation "L₀" => Alphabet P q r
local notation "π" => Coeff.pi p t


abbrev MarkChoices := ∀ d₀, Pointers (W.atPanel d₀) ht hn (menu d₀)

theorem choices_exist (sur : ∀ d₀ j, Function.Surjective (menu d₀ j).q) :
    Nonempty (W.MarkChoices hn menu ht) :=
  ⟨fun d₀ => Classical.choice (pointers_exist _ ht hn (menu d₀) (sur d₀))⟩

variable (marks : W.MarkChoices hn menu ht)
    (test : ∀ d₀, ℕ → List (Sigma ((W.series he hn menu).X d₀)) → Bool)

def basePoint (a₀ : ℕ) : (W.atPanel a₀).Vertex :=
  Classical.choice (W.reference_exists he a₀)

def localInk (n : ℕ) (a₀ : ℕ) : W.atInput he hn menu a₀ → Ink V p m t W.count n R q I :=
  stain (W.atPanel a₀) ht hn (menu a₀) P label value ⟨0,W.count_pos⟩
    (W.basePoint he a₀) (marks a₀) B n R q

def signedField (a₀ : ℕ) (z : W.atInput he hn menu a₀) :=
  (W.atPanel a₀).χ (W.forget he hn menu a₀ z)

def combined (n r : ℕ) :
    (W.series he hn menu).Program (Ink V p m t W.count n R q I) (Alphabet P q r) :=
  fun a₀ => register P (W.signedField he hn menu a₀)
    (W.localInk he hn menu ht P label value marks n a₀) (test a₀) m B q r

local notation "r₀" => W.combined he hn menu ht P label value marks test n r

theorem local_tag (a₀ : ℕ) (z : W.atInput he hn menu a₀) :
    ((r₀ a₀).paint z).2.1.1 = label (W.signedField he hn menu a₀ z) := rfl

theorem local_shift (a₀ : ℕ) (z : W.atInput he hn menu a₀) {w : I}
    (tag : label (W.signedField he hn menu a₀ z) = some w) (j : Fin W.count) :
    ((r₀ a₀).paint z).2.2 j =
      tone (P w) m B n q (W.signedField he hn menu a₀ z)
      (traceInertia (W.atPanel a₀) ht hn (menu a₀) (marks a₀) z j) :=
  shift_read (W.atPanel a₀) ht hn (menu a₀) P label value _ _ (marks a₀) z tag B n R q j

theorem local_depth (a₀ : ℕ) (z : W.atInput he hn menu a₀) {w : I}
    (rule : LabelRule P label value m)
    (tag : label (W.signedField he hn menu a₀ z) = some w)
    (orbit : ∀ b, Initial.enough π r (B+2) (fun g => (P w b).representation g)) :
    let D := modules P W.count q r w
    let v := (r₀ a₀).value ∅ z (fun j => z j.val)
    Initial.covers D.left v ∧ Initial.covers D.right v :=
  register_depth P (W.signedField he hn menu a₀)
    (W.localInk he hn menu ht P label value marks n a₀) (test a₀) m B q r w z
    (rule.active _ w tag) orbit

end Series.Window
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Window.choices_exist
#print axioms MRField.Sampling.Series.Window.local_shift
#print axioms MRField.Sampling.Series.Window.local_depth
