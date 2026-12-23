import MRField.Release.QAProbeLedgerPair
import MRField.Release.QAProbeLedgerModel
import MRField.NativeActions
import MRField.LayerTrial

/-! The host actions on the actual trial, with the two selected
lifts. The stable target is fixed once before the marked draw. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 13700
namespace QAProbe.Ledger.Direct
open MRField MRField.Sampling MRField.Phase QAInterp MRField.ChangeLattice
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical
open QAProbe.Native QAProbe.Panel MRChecks.Power
attribute [local instance 5000] pieceAdd pieceModule

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C₀ : Type} {c : Atom (Arch.number k) (p^(m+1)) → C₀}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event) {Λ : Type} {W : Plan p l Λ}

local notation "π" => Coeff.pi p t
open MRField.Sampling.Series.Window
open MRField.FinitePair
variable [Algebra k ℂ] (C : ConstituentsAt A p t) {q n B : ℕ} (w : C.I)
    (d : trials C.pieces l q n B w)
local notation "P" => C.pieces
local notation "H" => C.proj w
local notation "D₀" => modules (C.pieces) l q n w
local notation "T₀" => C.test w d
local notation "M₀" => Matched.standard H C.B.pos C.B.bound D₀ d

def lifts : Lifts P d T₀ :=
  ⟨Model.first H D₀ d M₀, Model.second H D₀ d M₀ (Matched.standard_stable H C.B.pos C.B.bound D₀ d)⟩

variable (view : d.View) (ht : t ≤ m)
local notation "c₀" => offset (C.pieces w) q d.c false
local notation "c₁" => offset (C.pieces w) q d.c true
local notation "S" => Lifts.shape (lifts C w d) view ht

def form : (S).Form :=
  Matched.form H C.B.pos C.B.bound D₀ d c₀ c₁ view ht

variable {M : ℕ} (Y : F.Matrix M) (u v : Fin l → Fin M)

def actions : (S).Actions (form C w d view ht) F Y u v :=
  Matched.actions H C.B.pos C.B.bound D₀ d c₀ c₁ view ht F Y u v

end QAProbe.Ledger.Direct
#print axioms QAProbe.Ledger.Direct.lifts
#print axioms QAProbe.Ledger.Direct.form
#print axioms QAProbe.Ledger.Direct.actions
