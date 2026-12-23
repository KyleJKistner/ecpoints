import MRField.FaceWord
import MRField.FaceHull
import MRField.ScalePrimitive
import MRField.Release.QAInterpCutStable

/-! # From one pointwise adjusted cochain to the records on every proper face -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8000
namespace MRField.ChangeLattice
open MRField Orbit SAV QAInterp MRChecks.Power Finset
attribute [local instance 5000] pieceAdd pieceModule
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k} {p t m l M n d B : ℕ}
    [hp : Fact p.Prime] (P : QADuality.Piece A p t) (side : Bool) (c₀ : P.lattice)
    {F : Grid k p m t l M} {u v : Fin l → Fin M} {j : Fin l} {J : Finset (Fin l)}
local notation "π" => Coeff.pi p t
local notation "D" => insert j J
local notation "X" => P.values side F u v
local notation "σ" => actSign p t side


def adjusted (m B : ℕ) (χ : Character k) (g : GK k) : P.lattice :=
  if h : orderOf (submark p (m+1) t χ) = p^(t+1) then
    π • (π^B • P.value m side χ g) -
      scalar p t (signed side χ h g)⁻¹ • P.representation g c₀ + c₀
  else 0

theorem on_grid (B : ℕ) (S : Finset (Fin l)) :
    adjusted P side c₀ m B (F.χ (vertex u v S)) =
      shifted F u v σ P.representation (fun I => π^B • X I) c₀ S := by
  funext g
  rw [adjusted,dite_eq_left (F.order (vertex u v S))]
  rfl

variable {P side c₀} (T : Cut F u v side P.representation
    (fun I => (Coeff.pi p t)^B • P.values side F u v I) c₀ j J)
include T

theorem piece_equation {H : Finset (Fin l)} (hh : H ⊂ D) (n : ℕ) :
    FinitePair.Equation (fun g => P.representation g) π n H T.raw :=
  fun _ => T.identity (n+1) ⟨H,hh⟩

theorem piece_coefficient {Z : Fin l → Type} (χ : (∀ i, Z i) → Character k)
    (H : Finset (Fin l)) (z : ∀ i, Z i) (w : ∀ i : H, Z i.val) (hh : H ⊂ D)
    (agree : ∀ S ⊆ H, χ (FinitePair.vertex H z w S) = F.χ (vertex u v S)) :
    FinitePair.coefficient π (fun y => adjusted P side c₀ m B (χ y)) H z w =
      fun g => T.raw g H := by
  refine FinitePair.coefficient_eq P.regular _ _ _ _
    (shifted F u v σ P.representation (fun I => π^B • X I) c₀) ?_ _ (T.coefficient H hh)
  intro S hs
  rw [agree S hs]
  exact on_grid P side c₀ B S

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.on_grid
#print axioms MRField.ChangeLattice.piece_equation
#print axioms MRField.ChangeLattice.piece_coefficient
