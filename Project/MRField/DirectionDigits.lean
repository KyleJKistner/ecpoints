import MRField.Release.QAInterpPieceCodes

/-! # A common finite palette of shifts, independent of the sample and the number of directions -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 8100
namespace MRField.ChangeLattice
open QAInterp MRField Orbit SAV MRChecks.Power
attribute [local instance 5000] pieceAdd pieceModule
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k} {p t m n d B q r colors : ℕ}
    [hp : Fact p.Prime] (P : Bool → QADuality.Piece A p t)
local notation "π" => Coeff.pi p t

def digitBound (A : AbVar k) (p r : ℕ) := Nat.card (MRField.killed p (Geom A)) ^ r
def shadeCount (A : AbVar k) (p q : ℕ) := digitBound A p q ^ 2

theorem digit_bound (b : Bool) (r : ℕ) :
    Nat.card (Dig π r (P b).lattice) ≤ digitBound A p r := by
  have := finite_one A p t
  have := finite_digits (T := Trace A p t) π r
  exact (Nat.card_le_card_of_injective _ ((P b).digit_injective r)).trans
    (digits_bound A p t r)

def shade (q : ℕ) : PieceCode P q ↪ Fin (shadeCount A p q) := by
  have := pieceCode_finite P q
  let _ := Fintype.ofFinite (PieceCode P q)
  have le : Fintype.card (PieceCode P q) ≤ shadeCount A p q := by
    rw [← Nat.card_eq_fintype_card]
    exact pieceCode_bound P q
  exact (Fintype.equivFin (PieceCode P q)).toEmbedding.trans (Fin.castLEEmb le)

def unshade (q : ℕ) : Fin (shadeCount A p q) → PieceCode P q := by
  let _ : Nonempty (PieceCode P q) := ⟨fun b => 0⟩
  exact Function.invFun (shade P q)

theorem shade_left (q : ℕ) (w : PieceCode P q) : unshade P q (shade P q w) = w := by
  let _ : Nonempty (PieceCode P q) := ⟨fun b => 0⟩
  exact Function.leftInverse_invFun (shade P q).injective w

def offset (q : ℕ) (c : Fin (shadeCount A p q)) (b : Bool) : (P b).lattice :=
  pieceShift P (unshade P q c) b

def inertia_code (m B n q : ℕ) (χ : Character k) (τ : GK k) : PieceCode P q :=
  fun b => truncate q (Submodule.Quotient.mk
    (π^B • (P b).value m b χ τ) : Dig π n (P b).lattice)

def tone (m B n q : ℕ) (χ : Character k) (τ : GK k) : Fin (shadeCount A p q) :=
  shade P q (inertia_code P m B n q χ τ)

theorem offset_at (m B n q : ℕ) (χ : Character k) (τ : GK k) (b : Bool) :
    offset P q (tone P m B n q χ τ) b =
      multiplier p t b • representative (truncate q (Submodule.Quotient.mk
        (π^B • (P b).value m b χ τ) : Dig π n (P b).lattice)) := by
  rw [offset,tone,shade_left]
  rfl

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.digit_bound
#print axioms MRField.ChangeLattice.shade_left
#print axioms MRField.ChangeLattice.offset_at
