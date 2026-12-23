import MRField.Release.QAProbeLedgerBook
import MRField.Release.QAProbeLedgerCut
import MRField.FaceReadings

/-! The two cuts supplied on a punctured grid land in the actual
candidate lattices on every recorded proper face of the front. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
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
open MRField.Arrays
variable {X : Fin l → Type} {Γ : Type} (strip : ∀ i, X i → F.OptionAt i)
    (paint : (∀ j, X j) → Γ) (test : ℕ → List (Sigma X) → Bool)
variable {M N : ℕ} (j : Fin l) (ht : t ≤ m) (E : ByOption F) (Y : F.Matrix M)
    (u v : Fin l → Fin M) (J' : Finset (Fin l))

structure Tables (N : ℕ) where
  first : ScaledTable F j ht E Y u v J' false (P w false) c₀ B N
  second : ScaledTable F j ht E Y u v J' true (P w true) c₁ B N

namespace Tables
variable {F P d j ht E Y u v J'} (Z : Tables F P d j ht E Y u v J' N)
    {H : Finset (Fin l)} (hh : H ⊂ insert j J') (z a₀ : ∀ i, X i)

local notation "m₀" => register P (fun y => F.χ (plain F strip y)) paint test m B q n
local notation "s₀" => MRField.Arrays.Marking.value m₀ H z (fun i => a₀ i.val)
local notation "z₀" => F.corner Y u
local notation "v₀" => F.corner Y v
local notation "G₀" => SAV.GK k

include hh T in
theorem occurs (lo : plain F strip z = z₀) (hi : ∀ i ∈ H, strip i (a₀ i) = v₀ i)
    (front : ↑H ⊆ d.B) (seen : s₀ ∈ d.T H) :
    (D₀).Occurs d.T d.c d.B H s₀ (fun g => Z.first.cut.raw g H) (fun g => Z.second.cut.raw g H) := by
  refine ⟨front,seen,?_⟩
  exact congrArg₂
    (fun (x : SAV.GK k → (P w false).lattice) (y : SAV.GK k → (P w true).lattice) =>
      FinitePair.decode (FinitePair.encode π n x y))
    (record_cut F (P w false) false c₀ B T.x Z.first hh strip z a₀ lo hi)
    (record_cut F (P w true) true c₁ B T.y Z.second hh strip z a₀ lo hi)

def Inside (H : Finset (Fin l)) : Prop :=
  ∀ g, Z.first.cut.raw g H ∈ (D₀).P d.T d.c d.B ∧
    Z.second.cut.raw g H ∈ (D₀).Q d.T d.c d.B

include hh
theorem fit (mem : Z.Inside H) : fits F P d T z₀ v₀ H :=
  ⟨fit_cut F (P w false) false c₀ B T.x Z.first hh (fun g => (mem g).1),
   fit_cut F (P w true) true c₁ B T.y Z.second hh (fun g => (mem g).2)⟩

theorem read (mem : Z.Inside H) (g : GK (Arch.number k)) :
    entry F P d T z₀ v₀ g H =
      (T.x.val ⟨_,(mem ((Arch.group k).symm g)).1⟩,T.y.val ⟨_,(mem ((Arch.group k).symm g)).2⟩) :=
  Prod.ext (read_cut F (P w false) false c₀ B T.x Z.first hh (fun g => (mem g).1) g)
    (read_cut F (P w true) true c₁ B T.y Z.second hh (fun g => (mem g).2) g)

end Tables
end QAProbe.Ledger
#print axioms QAProbe.Ledger.Tables.occurs
#print axioms QAProbe.Ledger.Tables.Inside
#print axioms QAProbe.Ledger.Tables.fit
#print axioms QAProbe.Ledger.Tables.read
