import MRField.Release.QAProbeLedgerColumn
import MRField.ScaledPieceTable

/-! Compare the candidate column with the proper-face cut supplied
by the actual scaled interpolation on the unmarked grid. -/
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

local notation "D" => column F P side c₀ B ρ
variable {M n : ℕ} {j : Fin l} {ht : t ≤ m} {E : ByOption F} {Y : F.Matrix M}
    {u v : Fin l → Fin M} {J' : Finset (Fin l)}
    (T : ScaledTable F j ht E Y u v J' side P c₀ B n)
    {H : Finset (Fin l)} (hh : H ⊂ insert j J')

local notation "z₀" => F.corner Y u
local notation "v₀" => F.corner Y v
local notation "G₀" => matrixGrid F j ht Y

include hh

theorem raw_cut :
    (D).raw z₀ v₀ H = π^#H • (fun g => T.cut.raw g H) := by
  rw [← T.cut.coefficient H hh]
  unfold Column.raw
  apply congrArg (fun f => MRChecks.Raw.diff f ∅ H)
  funext S
  rw [grid_face]
  exact on_grid P side c₀ (F := G₀) (u := u) (v := v) B S

theorem fit_cut (inside : ∀ g, T.cut.raw g H ∈ L) :
    (D).Fits z₀ v₀ H := by
  intro g
  exact ⟨⟨_,inside g⟩,congrFun (raw_cut F P side c₀ B ρ T hh) g⟩

theorem read_cut (inside : ∀ g, T.cut.raw g H ∈ L) (g : GK (Arch.number k)) :
    (D).coeff z₀ v₀ g H = ρ.val ⟨_,inside ((Arch.group k).symm g)⟩ :=
  (D).decode_eq _ (y := ⟨_,inside _⟩) (congrFun (raw_cut F P side c₀ B ρ T hh) _)

variable {X : Fin l → Type} (strip : ∀ i, X i → F.OptionAt i) (z w : ∀ i, X i)

include ρ in
theorem record_cut (lo : plain F strip z = z₀) (hi : ∀ i ∈ H, strip i (w i) = v₀ i) :
    FinitePair.coefficient π (fun a => adjusted P side c₀ m B (F.χ (plain F strip a)))
      H z (fun i => w i.val) = fun g => T.cut.raw g H := by
  apply FinitePair.coefficient_eq P.regular _ _ _ _
    (fun S => adjusted P side c₀ m B (F.χ (face F z₀ v₀ S))) _ _
    (raw_cut F P side c₀ B ρ T hh)
  intro S hs
  rw [vertex F H strip z w hs,lo]
  have same : face F z₀ (plain F strip w) S = face F z₀ v₀ S := by
    funext i
    by_cases h : i ∈ S
    · simp [face,plain,h,hi i (hs h)]
    simp [face,h]
  rw [same]

end QAProbe.Ledger
#print axioms QAProbe.Ledger.raw_cut
#print axioms QAProbe.Ledger.fit_cut
#print axioms QAProbe.Ledger.read_cut
#print axioms QAProbe.Ledger.record_cut
