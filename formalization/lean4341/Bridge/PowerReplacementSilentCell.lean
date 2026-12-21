import Bridge.PowerReplacementSilentCharge
import Bridge.PowerReplacementSilentRange
import Bridge.PowerReplacementSilentObserved

/-!
# A full replacement cell of marked extensions

A single image condition and a uniform slot cutoff suffice for every
replacement. The embedding into the marked space preserves all inertia
labels. Its range is the event used to restrict the coarser arithmetic
criterion for a given rank stratum.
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
variable {J : ConductorBands E m ℓ}
namespace SilentBand
variable (P : J.SilentBand) [Fintype G] {a : ℕ} {Y : ℝ}
  (y : Tame.Coordinates p a G Y) (odd : 3 ≤ p.val)
variable {X : ℝ}

structure Live (X : ℝ) : Prop where
  onto : P.span y = ⊤
  fits : ∀ x, (P.charge y odd x : ℝ) ≤ X

theorem live_of_witness (x : P.Draw y odd) (φ : ↥(MarkedSpace G X))
    (eq : P.assembled y odd x = φ.val.val)
    (fits : ∀ u, (P.charge y odd u : ℝ) ≤ X) : P.Live y odd X :=
  ⟨(P.surjective_iff y odd x).mp (eq.symm ▸ φ.val.property.2),fits⟩

def keep (X : ℝ) (φ : ↥(MarkedSpace G X)) : Prop :=
  ∃ x : P.Draw y odd, P.assembled y odd x = φ.val.val

namespace Live
variable {P y odd} (h : P.Live y odd X)

def character (h : P.Live y odd X) (x : P.Draw y odd) :
    {f : Tame.Characters G X // Tame.onto f} :=
  ⟨⟨P.assembled y odd x,P.assembled_lc y odd x,_,P.admits y odd x,h.fits x⟩,
    (P.surjective_iff y odd x).mpr h.onto⟩

def mark (h : P.Live y odd X) : P.Draw y odd ↪ ↥(MarkedSpace G X) where
  toFun x := ⟨Tame.markOnto (h.character x),Tame.markOnto_mem (h.character x)⟩
  inj' := fun _ _ he => P.injective y odd
    (congrArg (fun z : ↥(MarkedSpace G X) => z.val.val) he)

theorem mark_val (x : P.Draw y odd) : (h.mark x).val.val = P.assembled y odd x := rfl

theorem keep_iff (φ : ↥(MarkedSpace G X)) :
    P.keep y odd X φ ↔ φ ∈ Set.range h.mark :=
  ⟨fun ⟨x,e⟩ => ⟨x,Subtype.ext (Subtype.ext e)⟩,
    fun ⟨x,e⟩ => ⟨x,congrArg (fun z : ↥(MarkedSpace G X) => z.val.val) e⟩⟩

def all (h : P.Live y odd X) : P.Draw y odd ≃ {φ // P.keep y odd X φ} :=
  (Equiv.ofInjective _ h.mark.injective).trans
    (Equiv.subtypeEquivRight fun φ => (h.keep_iff φ).symm)

theorem observed (hG : IsPGroup p.val G) (x : P.Draw y odd) :
    J.Observed y odd hG (P.core y odd x) (P.result y odd (P.core y odd x) x.2) (h.mark x) :=
  P.observed y odd x hG _ rfl

end Live

theorem keep_available (hG : IsPGroup p.val G) {φ : ↥(MarkedSpace G X)}
    (hk : P.keep y odd X φ) : J.Available y odd hG φ := by
  obtain ⟨x,e⟩ := hk
  have h := P.observed y odd x hG φ e.symm
  exact ⟨h.baseline,h.divisor,_,J.found y odd _ φ h.kind,h.rest⟩

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.live_of_witness
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Live.mark
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Live.all
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.keep_available
