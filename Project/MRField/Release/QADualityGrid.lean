import MRField.Release.QADualityNormalize
import MRField.Release.QADualityReadings
import MRField.Release.QAInterpActual

/-!
# Primitive projected inputs for the two orientations of the grid

Choices are made once per character and constituent. They do not depend
on the alternatives, the readings or the vertex that presents the
character. A supported point tower can differ from the first full tower
chosen by QAInterp.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7800
namespace QADuality
open MRField Orbit SAV QAInterp MRChecks.Power MRScout.Lattice
open scoped Classical
variable {k : Type} [Field k] (A : SAV.AbVar k) {p a : ℕ} [hp : Fact p.Prime]
local notation "G" => GK k
local notation "Y" => QAInterp.Trace A p a
local notation "V" => Change.fibre A p a k
local notation "X" => Tors A p a k
local notation "D" => Change.D A p a k
local notation "E" => param A p a k
local notation "R" => Coeff.O p a
local notation "ϖ" => Coeff.pi p a
local notation "ρ" => QAInterp.rep (pointAction A k) p a
local notation "γ" => untwisted (pointAction A k) p a

namespace Piece
variable {A} (C : Piece A p a) [NumberField k]
    {m l M d n : ℕ} (b : Bool) (χ : Character k)

/-- Support is witnessed by a finite level in a projected point tower. -/
def Active (m : ℕ) (b : Bool) (χ : Character k) : Prop :=
  ∃ (h : orderOf (submark p (m+1) a χ) = p^(a+1))
    (Z : PointTower A p a (signed b χ h) (signed_lc b χ h)),
    C.Supported (signed b χ h) (signed_lc b χ h)
      (C.fromTower (signed b χ h) (signed_lc b χ h) Z)

theorem active_of_point (h : atLayer A p a (m+1) χ)
    (nz : C.Supported (signed b χ h.choose) (signed_lc b χ h.choose)
      (fun g => C.project (QAInterp.point A p a m b χ g))) : C.Active m b χ := by
  refine ⟨h.choose,(witness A b χ h).choose,?_⟩
  simp only [QAInterp.point,dite_eq_left h] at nz
  exact nz

/-- Both the Kummer property and the comparison with a projected tower
are retained when making the characterwise choice. -/
def Valid (m : ℕ) (b : Bool) (χ : Character k) (x : G → C.lattice) : Prop :=
  ∃ h : orderOf (submark p (m+1) a χ) = p^(a+1),
    C.FromPoints (signed b χ h) (signed_lc b χ h) x ∧
    (¬C.KilledAt (signed b χ h) (signed_lc b χ h) x 1) ∧
    ∃ (Z : PointTower A p a (signed b χ h) (signed_lc b χ h)) (i : ℕ),
      C.Normalizes (signed b χ h) (signed_lc b χ h)
        (C.fromTower (signed b χ h) (signed_lc b χ h) Z) x i

theorem valid_exists (h : C.Active m b χ) : ∃ x, C.Valid m b χ x := by
  obtain ⟨o,Z,hZ⟩ := h
  obtain ⟨i,x,hn,hx,ne⟩ := C.normalize _ _ (C.fromTower_spec _ _ Z) hZ
  exact ⟨x,o,hx,ne,Z,i,hn⟩

def value (m : ℕ) (b : Bool) (χ : Character k) : G → C.lattice :=
  if h : C.Active m b χ then (C.valid_exists b χ h).choose else 0

theorem valid (h : C.Active m b χ) : C.Valid m b χ (C.value m b χ) := by
  rw [value,dite_eq_left h]
  exact (C.valid_exists b χ h).choose_spec

theorem value_primitive (h : C.Active m b χ) :
    C.value m b χ ∉ multiples ϖ 1 (G → C.lattice) := by
  obtain ⟨o,_,ne,_⟩ := C.valid b χ h
  exact C.primitive _ _ ne

variable (F : Grid k p m a l M) (u v : Fin l → Fin M)
    {W : Type} (places : W → Set (GK k)) (ψ : W → GK k → Indices p a)
    (I : Set (GK k)) (τ : Fin l → Fin M → GK k)

def values (S : Finset (Fin l)) := C.value m b (F.χ (vertex u v S))

theorem good (S : Finset (Fin l)) (h : C.Active m b (F.χ (vertex u v S)))
    (hl : LocalData A F u v b places ψ I τ S) :
    Good (T := ↥C.lattice) F u v (actSign p a b) C.representation (C.localTests places ψ) I τ
      (C.values b F u v) S := by
  obtain ⟨o,hx,_,_⟩ := C.valid b _ h
  exact ⟨hx.cross,hx.local_mem places ψ hl.1,
    fun g hg => hx.quiet g (hl.2.1 g hg).1 (hl.2.1 g hg).2,
    fun i j hij => hx.quiet _ (hl.2.2 i j hij).1 (hl.2.2 i j hij).2⟩

theorem palette_finite (n l d : ℕ) : Finite (Color ϖ n l d C.lattice) := by
  have := C.finite 1
  exact finite_color ϖ n l d
end Piece
end QADuality
#print axioms QADuality.Piece.active_of_point
#print axioms QADuality.Piece.valid
#print axioms QADuality.Piece.value_primitive
#print axioms QADuality.Piece.good
#print axioms QADuality.Piece.palette_finite
