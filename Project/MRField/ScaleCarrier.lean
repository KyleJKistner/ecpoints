import MRField.DigitTests

/-! # Passage from a saturated summand to the lattice detected at level one -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4900
namespace MRField.ChangeLattice
open Ambient Orbit Isogeny QAInterp MRChecks.Power SAV
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t b : ℕ} [Fact p.Prime] (N : Candidates A p t b)
local notation "ϖ" => Coeff.pi p t
local notation "R" => Coeff.O p t
local notation "M" => Trace A p t
local notation "P" => carrier N
variable {T : Type} [AddCommGroup T] [Module (Coeff.O p t) T]
    (i : T →ₗ[Coeff.O p t] Trace A p t)
    {ρ : GK k →* Module.End (Coeff.O p t) T}

theorem carrier_regular : regular ϖ P := by
  intro n x y h
  exact Subtype.ext (regular_tate p t (Geom A) n (congrArg Subtype.val h))

def transfer : T →ₗ[R] P :=
  ((ϖ^b) • i).codRestrict _ fun x => inside N (i x)

theorem transfer_val (y : T) : (P).subtype (transfer N i y) = i (ϖ^b • y) :=
  (map_smul i _ _).symm

theorem transfer_action (hi : ∀ g y, i (ρ g y) = actionOn A p t g (i y))
    (g : GK k) (y : T) :
    transfer N i (ρ g y) = representation N g (transfer N i y) := by
  apply Subtype.ext
  change ϖ^b • i (ρ g y) = actionOn A p t g (ϖ^b • i y)
  rw [hi,map_smul]

variable {W : Type} (places : W → Set (GK k)) (ψ : W → GK k → Indices p t)

theorem transfer_local (z : GK k → T) (h : (fun g => i (z g)) ∈ conditions A places ψ) :
    (fun g => transfer N i (z g)) ∈ tests N places ψ :=
  (conditions A places ψ).smul_mem (ϖ^b) h

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.transfer_action
#print axioms MRField.ChangeLattice.transfer_local
