import MRField.CarryPuncture
import MRField.ScaleCarrier
import MRField.Release.QAInterpActiveGrid

/-! # Detect on one isogenous lattice and interpolate on any saturated constituent -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8600
namespace MRField.ChangeLattice
open Orbit SAV QAInterp MRChecks.Power MRChecks.Interpolation Finset
attribute [local instance 5000] pieceAdd pieceModule
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k} {p t m l M n d b : ℕ}
    [hp : Fact p.Prime] (P : QADuality.Piece A p t) (F : Grid k p m t l M)
    (u v : Fin l → Fin M) (side : Bool) (j : Fin l) (J : Finset (Fin l)) (c₀ : P.lattice)
    {W : Type} (places : W → Set (GK k)) (ψ : W → GK k → Indices p t)
    (I : Set (GK k)) (τ : Fin l → Fin M → GK k) (list : Fin d → GK k)
local notation "π" => Coeff.pi p t
local notation "D" => insert j J
local notation "X" => P.values side F u v
local notation "X₀" => (fun S => π^b • X S)

theorem piece_return (N : Ambient.Candidates A p t b)
    (out : j ∉ J) (prec : #D ≤ n)
    (active : ∀ S ⊂ D, P.Active m side (F.χ (vertex u v S)))
    (mono : ∀ H ⊂ D, Mono (T := ↥P.lattice) π τ list u v H X n)
    (detect : Detects (T := ↥(carrier N)) π (representation N) (tests N places ψ) I list)
    (loc : ∀ S ⊂ D, LocalData A F u v side places ψ I τ S) :
    Nonempty (Cut (V := ↥P.lattice) F u v side P.representation X₀ c₀ j J) ∧
    ∀ S ⊂ D, ∀ i a, vertex u v S i ≠ a → X₀ S (τ i a) = 0 := by
  have good := fun S hs => P.good side F u v places ψ I τ S (active S hs) (loc S hs)
  obtain ⟨raw,missing,read,cross⟩ := return_puncture (T := ↥P.lattice) (V := ↥(carrier N))
    (W := Trace A p t) (L := P.localTests places ψ) (ρ := P.representation)
    (transfer N P.lattice.subtype) P.lattice.subtype (carrier N).subtype
    (transfer_val N P.lattice.subtype) (fun a y => (P.multiples_iff y a).mp)
    (transfer_action N P.lattice.subtype (fun _ _ => rfl))
    (fun z hz => transfer_local N P.lattice.subtype places ψ z hz)
    (carrier_regular N) detect prec mono good c₀
  refine ⟨⟨⟨out,P.regular,raw,missing,read,cross⟩⟩,?_⟩
  intro S hs i a ha
  exact (congrArg (fun y : P.lattice => π^b • y) ((good S hs).2.2.2 i a ha)).trans
    (smul_zero _)

theorem scale_mono {H : Finset (Fin l)}
    (mono : Mono (T := ↥P.lattice) π τ list u v H X n) :
    Mono (T := ↥P.lattice) π τ list u v H X₀ n :=
  carry_mono (T := ↥P.lattice) (V := ↥P.lattice)
    (π^b • LinearMap.id) mono

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.piece_return
#print axioms MRField.ChangeLattice.scale_mono
