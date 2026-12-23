import MRField.Release.QAProbeClearing
import MRField.PieceLedger

/-! A column in the actual lattice selected by a finite table.
We use the host's adjusted cochain on each character. At an integral
face the division in a recorded letter recovers exactly this column. -/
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
variable (P : QADuality.Piece A p t) (side : Bool) (c₀ : P.lattice) (B : ℕ)
    {R : Type} [AddCommGroup R] [Module (ZMod p) R]
    {L : Submodule (Coeff.O p t) ↥P.lattice}
    (ρ : MRChecks.Generators.Reduction (p := p) (Coeff.pi p t) L R)

def column : Column F (↥P.lattice) (↥L) R where
  val z := adjusted P side c₀ m B (F.χ z)
  h := 0
  inc := L.subtype
  inj := Subtype.val_injective
  regular := P.regular
  red := ρ.val
  kill x := by rw [ρ.linear,ρ.zero,zero_smul]

local notation "D" => column F P side c₀ B ρ

def clearing (n : ℕ) (floor : multiples π n (↥P.lattice) ≤ L) : (D).Clearing where
  depth := n
  point z g := ⟨π^n • (D).val z g,floor ⟨_,rfl⟩⟩
  eq _ _ := rfl

variable (u v : F.Vertex) (H : Finset (Fin l))

def integral (g : SAV.GK k) : L :=
  Column.Clearing.lifted («D» := D) u v H (Arch.group k g)

theorem integer (fit : (D).Fits u v H) :
    (D).raw u v H = π^#H • fun g => (integral F P side c₀ B ρ u v H g).val := by
  funext g
  rw [Pi.smul_apply,integral,Column.Clearing.lifted,dite_eq_left fit]
  exact (congrArg ((D).raw u v H) ((Arch.group k).symm_apply_apply g).symm).trans (fit _).choose_spec

theorem digit (fit : (D).Fits u v H) (g : SAV.GK k) :
    ρ.val (integral F P side c₀ B ρ u v H g) = (D).coeff u v (Arch.group k g) H :=
  Column.Clearing.read («D» := D) u v H _ fit

variable {X : Fin l → Type} (strip : ∀ i, X i → F.OptionAt i)
    (z w : ∀ i, X i)

def plain (z : ∀ i, X i) : F.Vertex := fun i => strip i (z i)

theorem vertex {S : Finset (Fin l)} (sub : S ⊆ H) :
    plain F strip (FinitePair.vertex H z (fun i => w i.val) S) =
      face F (plain F strip z) (plain F strip w) S := by
  funext j
  by_cases hj : j ∈ S
  · simp [plain,FinitePair.vertex,face,hj,sub hj]
  simp [plain,FinitePair.vertex,face,hj]

local notation "z₀" => plain F strip z
local notation "w₀" => plain F strip w

theorem divides (fit : (D).Fits z₀ w₀ H) :
    FinitePair.coefficient π (fun a => adjusted P side c₀ m B (F.χ (plain F strip a)))
      H z (fun i => w i.val) =
      fun g => (integral F P side c₀ B ρ z₀ w₀ H g).val := by
  apply FinitePair.coefficient_eq P.regular _ _ _ _
    (fun S => (D).val (face F z₀ w₀ S)) _ _ (integer F P side c₀ B ρ z₀ w₀ H fit)
  intro S hs
  rw [vertex F H strip z w hs]
  rfl

end QAProbe.Ledger
#print axioms QAProbe.Ledger.column
#print axioms QAProbe.Ledger.clearing
#print axioms QAProbe.Ledger.integer
#print axioms QAProbe.Ledger.digit
#print axioms QAProbe.Ledger.vertex
#print axioms QAProbe.Ledger.divides
