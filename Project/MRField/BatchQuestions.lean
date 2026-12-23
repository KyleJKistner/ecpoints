import MRField.WindowObstruction
import MRField.CombinedQuestions

/-! # A common list of prime tests and one injective numbering for every possible frame -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m n : ℕ} [hp : Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {E : Character k → Prop}


open Arrays MRChecks.Relabel MRChecks.Tags MeasureTheory
open MRChecks.Patterns MRChecks.Blocks
namespace Series.Window
variable {f : Character k → Finset ℕ} {d colors l cap : ℕ}
    (W : Window s c E f a b J ε p d colors l cap)
    (he : 0 < ε) (hn : 1 < n)
open QAProbe QAProbe.Record MRChecks.Layout MRField.FinitePair
variable {Γ Λ I : Type} [Fintype I] (T : I → Plan p W.count Λ)
    [∀ i, Module.Finite (ZMod p) (T i).V] [∀ i, Module.Finite (ZMod p) (T i).W]
    (request : ℕ → I → Catalogue L)

def catalogueAt (d₀ : ℕ) (_ : Fin W.count) : Catalogue L := Catalogue.combine (request d₀)
def menuAt := menus W.family (W.catalogueAt request)

theorem menuAt_onto (d₀ : ℕ) (z : Fin W.count) :
    Function.Surjective (W.menuAt request d₀ z).q :=
  Catalogue.onto (W.family.panels d₀) _

theorem catalogueAt_includes (d₀ : ℕ) (z : Fin W.count) (i : I) :
    (W.catalogueAt request d₀ z).Includes (request d₀ i) :=
  Catalogue.includes (request d₀) i

variable (ask : ∀ d₀ i, Question (T i) →
    QAProbe.Record.Triple ((W.series he hn (W.menuAt request)).X d₀) → Prop)

def recordAll (d₀ : ℕ) := allTests T (ask d₀)

theorem recordAll_stores (d₀ : ℕ)
    (m : Marking ((W.series he hn (W.menuAt request)).X d₀) Γ Λ)
    (h : m.test = W.recordAll he hn T request ask d₀) (i : I) :
    Stores (encodeOne T i) (ask d₀ i) m :=
  stores_all T (ask d₀) m h i

end Series.Window
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Window.catalogueAt_includes
#print axioms MRField.Sampling.Series.Window.recordAll_stores
