import MRField.DirectionDigits
import MRField.PointDepth
import MRField.BookDepth
import MRField.BookCover

/-! # Actual recorded values for a finite family of rational constituents -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 8100
namespace MRField.ChangeLattice
open QAInterp MRField Orbit SAV MRChecks.Power
attribute [local instance 5000] pieceAdd pieceModule
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k} {p t m n d B q r colors : ℕ}
    [hp : Fact p.Prime] {I : Type} (P : I → Bool → QADuality.Piece A p t)
    {l : ℕ} {X : Fin l → Type} {Γ : Type}
    (χ : (∀ j, X j) → Character k)
    (paint : (∀ j, X j) → Γ) (test : ℕ → List (Sigma X) → Bool)
local notation "π" => Coeff.pi p t


abbrev Alphabet (q r : ℕ) := FinitePair.Book π r (shadeCount A p q) (fun i => ↥(P i false).lattice) (fun i => ↥(P i true).lattice)

theorem finite_alphabet [Finite I] (q r : ℕ) : Finite (Alphabet P q r) := by
  have : ∀ i, Finite (FinitePair.Digit π r ↥(P i false).lattice) := fun i => (P i false).finite _
  have : ∀ i, Finite (FinitePair.Digit π r ↥(P i true).lattice) := fun i => (P i true).finite _
  exact FinitePair.book_finite

def readings (m B q : ℕ) (b : Bool) (i : I) (c : Fin (shadeCount A p q)) (z : ∀ j, X j) : GK k → (P i b).lattice :=
  adjusted (P i b) b (offset (P i) q c b) m B (χ z)

def register (m B q r : ℕ) : Arrays.Marking X Γ (Alphabet P q r) :=
  FinitePair.record π r (shadeCount A p q) (fun i => ↥(P i false).lattice) (fun i => ↥(P i true).lattice)
    (readings P χ m B q false) (readings P χ m B q true) paint test

abbrev modules (l q r : ℕ) (i : I) :
    FinitePair.Data π r l (shadeCount A p q) (Alphabet P q r) ↥(P i false).lattice ↥(P i true).lattice := by
  have := (P i false).finite r
  have := (P i true).finite r
  exact FinitePair.ledger (M := (fun i => ↥(P i false).lattice)) (N := (fun i => ↥(P i true).lattice)) l (shadeCount A p q) i

def cap (A : AbVar k) (p q r : ℕ) :=
  shadeCount A p q * digitBound A p r + shadeCount A p q * digitBound A p r

theorem bound (l q r : ℕ) (i : I) :
    (shadeCount A p q) * (modules P l q r i).left.grade.cap +
    (shadeCount A p q) * (modules P l q r i).right.grade.cap ≤ cap A p q r :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (digit_bound (P i) false r))
    (Nat.mul_le_mul_left _ (digit_bound (P i) true r))

theorem register_depth (m B q r : ℕ) (i : I) (z : ∀ j, X j)
    (act : ∀ b, (P i b).Active m b (χ z))
    (orbit : ∀ b, Initial.enough π r (B+2) (fun g => (P i b).representation g)) :
    let D := modules P l q r i
    let v := (register P χ paint test m B q r).value ∅ z (fun j => z j.val)
    Initial.covers D.left v ∧ Initial.covers D.right v := by
  have := (P i false).finite r
  have := (P i true).finite r
  obtain ⟨α,unit,h⟩ := point_depth (P i false) false (act false) B
  obtain ⟨β,unit',h'⟩ := point_depth (P i true) true (act true) B
  exact FinitePair.book_depth (M := (fun i => ↥(P i false).lattice)) (N := (fun i => ↥(P i true).lattice)) (l := r) i
    (readings P χ m B q false) (readings P χ m B q true) paint test
    (fun g => (P i false).representation g) (fun g => (P i true).representation g) z
    (P i false).regular (P i true).regular (orbit false) (orbit true) α β unit unit'
    (fun c => (h (offset (P i) q c false)).1) (fun c => (h' (offset (P i) q c true)).1)
    (fun c => (h (offset (P i) q c false)).2) (fun c => (h' (offset (P i) q c true)).2)

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.finite_alphabet
#print axioms MRField.ChangeLattice.bound
#print axioms MRField.ChangeLattice.register_depth
