import MRField.Release.QAProbeLedgerColumn
import MRField.WindowFailure
import MRField.Release.QAInterpTame

/-! A complete sheet on each candidate view of the common finite
table. Its integral lifts and admissibility guard depend only on
the underlying unmarked options. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8200
namespace QAProbe.Ledger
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
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event) {Λ : Type} {W : Plan p l Λ}

local notation "π" => Coeff.pi p t
open MRField.Sampling.Series.Window
variable {I : Type} {q n B : ℕ} (P : I → Bool → QADuality.Piece A p t)
    {w : I} (d : trials P l q n B w) (T : d.Test p)
local notation "D₀" => modules P l q n w
local notation "c₀" => offset (P w) q d.c false
local notation "c₁" => offset (P w) q d.c true

abbrev primal := column F (P w false) false c₀ B T.x
abbrev dual := column F (P w true) true c₁ B T.y

local notation "X₀" => primal F P d T
local notation "Y₀" => dual F P d T

def clear₀ : (X₀).Clearing := clearing F (P w false) false c₀ B T.x (n+1) le_sup_right
def clear₁ : (Y₀).Clearing := clearing F (P w true) true c₁ B T.y (n+1) le_sup_right

def fits (u v : F.Vertex) (H : Finset (Fin l)) :=
  (X₀).Fits u v H ∧ (Y₀).Fits u v H

def entry (u v : F.Vertex) (g : GK (Arch.number k)) (H : Finset (Fin l)) : T.X × T.Y :=
  ((X₀).coeff u v g H,(Y₀).coeff u v g H)

variable (view : d.View)
local notation "W₀" => view.plan T

def design : Design F W₀ where
  z := view.z
  o := view.o
  z_out := view.z_out
  o_out := view.o_out
  diff := view.different
  marks := fun _ _ => tameMarks k
  val := entry F P d T
  agree u v w g H eq := Prod.ext ((X₀).agree u v H w g eq) ((Y₀).agree u v H w g eq)

def admissible (cols : Fin 3 → F.Vertex) : Prop :=
  ∀ j, active W₀ j → fits F P d T (cols 0) (slotAlt F cols j) (j.image Prod.fst)

theorem at_slot (cols : Fin 3 → F.Vertex) (j : Slots l) (act : active W₀ j)
    (g : GK (Arch.number k)) :
    (design F P d T view).joint cols g j =
      entry F P d T (cols 0) (slotAlt F cols j) g (j.image Prod.fst) := by
  rw [Design.joint,ite_eq_left act]
  rfl

end QAProbe.Ledger
#print axioms QAProbe.Ledger.primal
#print axioms QAProbe.Ledger.dual
#print axioms QAProbe.Ledger.clear₀
#print axioms QAProbe.Ledger.clear₁
#print axioms QAProbe.Ledger.design
#print axioms QAProbe.Ledger.admissible
#print axioms QAProbe.Ledger.at_slot
