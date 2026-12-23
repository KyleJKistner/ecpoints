import MRField.DigitSilence

/-! # The precise set of fixed good places with ramified twist -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6500
namespace MRField.ChangeLattice
open Ambient Orbit Isogeny QAInterp MRChecks.Power SAV
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t b : ℕ} [Fact p.Prime] (N : Candidates A p t b)
local notation "ϖ" => Coeff.pi p t
local notation "R" => Coeff.O p t
local notation "M" => Trace A p t
local notation "Δ" => delta p t (Geom A)
local notation "Y" => Points p t (Geom A)
open OAI.NumberTheory.Transcendence.Arith.Local
local notation "P" => carrier N
variable {φ : GK k →* Indices p t} (hc : IsLocallyConstant φ)
local notation "W" => Change.model A φ hc


def Covers (B : Marks k) (S : Set (Site k)) (A : AbVar k)
    (φ : GK k →* Indices p t) (s : Finset Marked) : Prop :=
  ∀ v, v ∈ s ↔ ∃ w ∈ S, v = atSite B w ∧ suitable A φ v

end MRField.ChangeLattice
