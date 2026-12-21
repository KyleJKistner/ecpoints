import Bridge.PowerReplacementSilentFibre
import Bridge.PowerReplacementSilentCell

/-!
# Exact atom counts in the original marked space

These are counts for the intersection with the actual replacement
cell. The coarser arithmetic condition by itself need not preserve
the number of occupied intervals or the type of the silent pivot.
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

variable (hG : IsPGroup p.val G) (c : (J.model y odd).A.Core)
  (z : (J.model y odd).A.Values (J.model y odd).I c)

def atom (X : ℝ) (φ : ↥(MarkedSpace G X)) :=
  P.keep y odd X φ ∧ J.Observed y odd hG c z φ

namespace Live
variable {P y odd} (h : P.Live y odd X)

theorem observed_iff (x : P.Draw y odd) :
    J.Observed y odd hG c z (h.mark x) ↔ P.outcome y odd x = ⟨c,z⟩ := by
  have hx : J.Observed y odd hG (P.outcome y odd x).1 (P.outcome y odd x).2 (h.mark x) :=
    h.observed hG x
  refine ⟨fun hz => J.unique y odd hG (h.mark x)
    (x := P.outcome y odd x) (z := ⟨c,z⟩) hx hz,?_⟩
  intro e
  rw [e] at hx
  exact hx

def atomEquiv (h : P.Live y odd X) :
    {x : P.Draw y odd // P.outcome y odd x = ⟨c,z⟩} ≃
      {φ : ↥(MarkedSpace G X) // P.atom y odd hG c z X φ} := by
  let f : {x : P.Draw y odd // P.outcome y odd x = ⟨c,z⟩} →
      {φ : ↥(MarkedSpace G X) // P.atom y odd hG c z X φ} :=
    fun u => ⟨h.mark u.val,⟨u.val,rfl⟩,(h.observed_iff hG c z u.val).mpr u.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · exact fun _ _ he => Subtype.ext (h.mark.injective (congrArg Subtype.val he))
  · intro u
    obtain ⟨x,e⟩ := (h.keep_iff u.val).mp u.property.1
    have hx := u.property.2
    rw [←e] at hx
    exact ⟨⟨x,(h.observed_iff hG c z x).mp hx⟩,Subtype.ext e⟩


include h in
theorem count :
    Nat.card {φ : ↥(MarkedSpace G X) // P.atom y odd hG c z X φ} =
      Fintype.card (J.lift y odd).Extra * P.pivotCount y odd c (target (J := J) y odd c z) :=
  (Nat.card_congr (h.atomEquiv hG c z).symm).trans (P.atom_count y odd c z)

end Live

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Live.atomEquiv
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Live.count
