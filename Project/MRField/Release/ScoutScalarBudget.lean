import MRField.Release.ScoutScalarSpace

/-!
# Linear cost for a bounded list of independent scalar readings

The dual classes were chosen to be detected on the prescribed
subgroup. Thus the inflation space can be zero. Reading on a basis
of the original module gives a separating family with linear size.
A dummy coordinate handles the zero-dimensional case as well.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Filter Topology Function Module
open scoped Classical

variable {B : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime]
    {H : Type} [AddCommGroup H] [Module (ZMod p) H]
    (a : GK B →* H ≃ₗ[ZMod p] H)
local notation "k" => ZMod p
local notation "D" => Dual k H
local notation "χ₀" => tateLine B p
local notation "id₀" => MonoidHom.id (GK B)

open MRChecks MRChecks.ScalarRows
variable {Γ Δ : Type} [Group Γ] [Group Δ] (r : Γ →* GK B)
    (φ : Γ →* Δ) (fixed : ∀ g ∈ φ.ker, a (r g) = 1)
    (triv : ∀ g ∈ φ.ker, tateLine B p (r g) = 1)
    (W : Submodule (ZMod p) (GK B → Dual (ZMod p) H))
    (fd : FiniteDimensional (ZMod p) W)
    (cross : ∀ y ∈ W, law (MonoidHom.id (GK B)) a y)

local notation "Y" => readers a r φ fixed triv W fd cross
variable [FiniteDimensional (ZMod p) H]
    (visible : ∀ y ∈ W, (∀ g ∈ φ.ker, y (r g) = 0) → y = 0)

def at_element (t : H) : Dual k (Dual k H) where
  toFun y := y t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def basis_read (i : Option (Fin (finrank k H))) : Dual k D :=
  at_element (i.elim 0 (Module.finBasis k H))

theorem basis_detects (z : D) (zero : ∀ i, basis_read i z = 0) : z = 0 := by
  apply (Module.finBasis k H).ext
  intro i
  exact zero (some i)

variable (d : ℕ) (m : ℝ)
    (room : (((finrank (ZMod p) H + 1 : ℕ) : ℝ) * d) ≤ m)

def basis_cost : Inflation.Dual Y d m where
  K := Option (Fin (finrank k H))
  test := basis_read
  separates := basis_detects
  Base := Fin 0 → k
  inflate := 0
  van y h := by
    have z : (y : W).val = 0 := visible _ y.property h
    exact ⟨0,Subtype.ext z.symm⟩
  room := by simpa [Module.finrank_pi_fintype] using room

include visible room fixed triv fd cross in
theorem choose_rows (enough : m ≤ (finrank k W : ℝ)) :
    ∃ t : H, ∃ y : Fin d → W,
      independent (fun g i => (y i).val (r g) t) φ := by
  let cost := basis_cost a r φ fixed triv W fd cross visible d m room
  obtain ⟨j,y,h⟩ := Inflation.dual Y d m cost enough
  exact ⟨Option.elim j 0 (Module.finBasis k H), y, h⟩

end MRScout.Residual
#print axioms MRScout.Residual.at_element
#print axioms MRScout.Residual.basis_read
#print axioms MRScout.Residual.basis_detects
#print axioms MRScout.Residual.basis_cost
#print axioms MRScout.Residual.choose_rows
