import Bridge.PowerReplacementConductorDirect
import Bridge.PowerReplacementUniqueness

/-!
# Existence and uniqueness of the observed row

A marked extension of the retained type, with the required selection
and no other visible projected mark in the deleted tame part, gives a
unique marked row. Its directions and final labels are consequences of
the extension. The criterion does not assume those labels are random.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support
open Assignment (Inputs)
open ECPoints.Conductor ECPoints.Conductor.HaarFinite
open ECPoints.Statement
attribute [local instance] isGalois_fixedField
variable {G : Type} [CommGroup G] {ℓ : G →* Sampling.Cyclic p (d+1)}

namespace ConductorBands
variable (J : ConductorBands E m ℓ) [Fintype G] {a : ℕ} {Y : ℝ}
  (y : Tame.Coordinates p a G Y) (odd : 3 ≤ p.val)
  (hG : IsPGroup p.val G) {X : ℝ} (φ : ↥(MarkedSpace G X))

abbrev Table := (J.model y odd).A.Marked (J.model y odd).I

structure Available : Prop where
  baseline : Removed.baseline ℓ J.T y =
    Removed.baseline ℓ J.T (Tame.markedCoordinates p odd hG φ)
  divisor : Removed.divisor J.T y =
    Removed.divisor J.T (Tame.markedCoordinates p odd hG φ)
  selected : ∃ v, (J.lift y odd).Found φ v ∧
    Removed.InvisibleOff ℓ J.T (Tame.markedCoordinates p odd hG φ) E v

theorem unique {x z : J.Table y odd} (h : J.Observed y odd hG x.1 x.2 φ)
    (k : J.Observed y odd hG z.1 z.2 φ) : x = z :=
  h.site_match.marked_eq k.site_match

theorem available_iff :
    J.Available y odd hG φ ↔ ∃! x : J.Table y odd, J.Observed y odd hG x.1 x.2 φ := by
  constructor
  · intro h
    obtain ⟨v,hv,hr⟩ := h.selected
    let I := (J.model y odd).I
    let u := hv.extract odd hG I
    let x : J.Table y odd := (J.lift y odd).down I u
    have hx : J.Observed y odd hG x.1 x.2 φ :=
      ⟨hv.kind,h.baseline,h.divisor,hr,fun i => congrArg ℓ (hv.label odd hG I i).symm,
        fun q => (hv.final_value odd hG I q).symm⟩
    exact ⟨x,hx,fun z hz => J.unique y odd hG φ hz hx⟩
  · rintro ⟨x,h,_⟩
    exact ⟨h.baseline,h.divisor,_,J.found y odd x.1 φ h.kind,h.rest⟩

variable {J y odd hG φ}

def Available.table (h : J.Available y odd hG φ) : J.Table y odd :=
  ((J.available_iff y odd hG φ).mp h).exists.choose

theorem Available.observed (h : J.Available y odd hG φ) :
    J.Observed y odd hG h.table.1 h.table.2 φ :=
  ((J.available_iff y odd hG φ).mp h).exists.choose_spec

theorem Available.table_eq (h : J.Available y odd hG φ) (x : J.Table y odd) :
    h.table = x ↔ J.Observed y odd hG x.1 x.2 φ :=
  ⟨fun e => e ▸ h.observed,fun k => J.unique y odd hG φ h.observed k⟩

end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.available_iff
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.Available.observed
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.Available.table_eq
