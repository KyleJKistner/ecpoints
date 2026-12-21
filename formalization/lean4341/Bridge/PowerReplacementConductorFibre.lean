import Bridge.PowerReplacementConductorOutcome

/-!
# The original fibres over a single conductor stratum

Separate the original extensions by the projected core only. The
Frobenius labels are read from each extension after forming the
fibres. The disjoint union of the fibres is equivalent to the set
of retained extensions, including when that set is empty.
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
  (hG : IsPGroup p.val G) (X : ℝ)

abbrev Kept := {φ : ↥(MarkedSpace G X) // J.Available y odd hG φ}

abbrev Cell (c : (J.model y odd).A.Core) :=
  {φ : ↥(MarkedSpace G X) // ∃ z, J.Observed y odd hG c z φ}

abbrev Grouped := Σ c, J.Cell y odd hG X c

variable (c : (J.model y odd).A.Core)

def readCell (w : J.Cell y odd hG X c) : (J.model y odd).A.Values (J.model y odd).I c :=
  fun q => ℓ (w.val.val.val (Frob q.val))

theorem read_observed (w : J.Cell y odd hG X c) :
    J.Observed y odd hG c (J.readCell y odd hG X c w) w.val := by
  obtain ⟨z,hz⟩ := w.property
  have h : J.readCell y odd hG X c w = z := funext hz.values
  rw [h]
  exact hz

theorem read_iff (w : J.Cell y odd hG X c) (z : (J.model y odd).A.Values (J.model y odd).I c) :
    J.readCell y odd hG X c w = z ↔ J.Observed y odd hG c z w.val :=
  ⟨fun e => e ▸ J.read_observed y odd hG X c w,fun h => funext h.values⟩

def mark : J.Grouped y odd hG X ↪ ↥(MarkedSpace G X) where
  toFun x := x.2.val
  inj' := by
    rintro ⟨c,φ,h⟩ ⟨d,ψ,k⟩ e
    change φ = ψ at e
    subst ψ
    have hc : c = d := h.choose_spec.site_match.core_eq k.choose_spec.site_match
    subst d
    rfl

theorem mark_range (φ : ↥(MarkedSpace G X)) :
    φ ∈ Set.range (J.mark y odd hG X) ↔ J.Available y odd hG φ := by
  constructor
  · rintro ⟨⟨c,ψ,h⟩,rfl⟩
    obtain ⟨z,hz⟩ := h
    exact ⟨hz.baseline,hz.divisor,_,J.found y odd c ψ hz.kind,hz.rest⟩
  · intro h
    exact ⟨⟨h.table.1,φ,h.table.2,h.observed⟩,rfl⟩

def partition : J.Grouped y odd hG X ≃ J.Kept y odd hG X :=
  (Equiv.ofInjective _ (J.mark y odd hG X).injective).trans
    (Equiv.subtypeEquivRight (J.mark_range y odd hG X))

theorem partition_val (x : J.Grouped y odd hG X) :
    (J.partition y odd hG X x).val = x.2.val := rfl

def atomEquiv (z : (J.model y odd).A.Values (J.model y odd).I c) :
    {w : J.Cell y odd hG X c // J.readCell y odd hG X c w = z} ≃
      {φ : ↥(MarkedSpace G X) // J.Observed y odd hG c z φ} where
  toFun w := ⟨w.val.val,(J.read_iff y odd hG X c _ _).mp w.property⟩
  invFun u := ⟨⟨u.val,z,u.property⟩,funext u.property.values⟩
  left_inv _ := rfl
  right_inv _ := rfl

end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.read_observed
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.mark
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.partition
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.atomEquiv
