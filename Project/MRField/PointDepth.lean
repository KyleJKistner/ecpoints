import MRField.Adjusted
import MRField.Release.Section8Shift

/-! # One unit character, valid for every shift of a fixed active class -/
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


def pointGrid (χ : Character k) (h : orderOf (submark p (m+1) t χ) = p^(t+1)) :
    Grid k p m t 0 1 where
  χ _ := χ
  factors _ _ := 1
  change _ _ := by simp
  order _ := h

theorem point_depth {χ : Character k} (h : P.Active m side χ) (B : ℕ) :
    ∃ α : GK k → Coeff.O p t, (∀ g, IsUnit (α g)) ∧
      ∀ c : P.lattice, (∀ g h, adjusted P side c m B χ (g*h) =
        adjusted P side c m B χ g + α g • P.representation g (adjusted P side c m B χ h)) ∧
        ∃ g, adjusted P side c m B χ g ∉ multiples π (B+2) P.lattice := by
  obtain ⟨o,_⟩ := P.valid side χ h
  let G := pointGrid χ o
  let w : Fin 0 → Fin 1 := fun _ => 0
  refine ⟨weight G w w σ ∅,fun g => (Group.isUnit _).map (scalar p t),fun c => ?_⟩
  have e : adjusted P side c m B χ = MRScout.Projected.adjusted P side G w w ∅ B c :=
    on_grid (F := G) (u := w) (v := w) P side c B ∅
  rw [e]
  exact ⟨MRScout.Projected.adjusted_crossed P side G w w ∅ h B c,
    MRScout.Projected.adjusted_primitive P side G w w ∅ h B c⟩

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.point_depth
