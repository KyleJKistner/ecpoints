import Bridge.PowerReplacementSilentAnchor
import Bridge.PowerResampleStrata

/-!
# The actual conductor cutoff suffices in the split tests

The selected prime row may differ from the observed one. Pairing it
with the retained generators and the anchor's silent prime gives
another admissible draw in the same cell. Its conductor charge is
positive and at most X.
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

variable {U : Type*} {good : ℕ → Prop}
  (F : BadFields U good) (cut : ℕ) (S : PrimeSet) (X : ℝ)
  {G : Type} [CommGroup G] {ℓ : G →* Sampling.Cyclic p (d+1)}

namespace Split

def Through (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (n : ℕ)
    (I : Band) : Prop :=
  ∀ P : ℕ, 0 < P → (P : ℝ) ≤ X →
    (∀ u, F.bad u → cut ≤ F.disc u → ¬rad (F.support u) ∣ P) →
    Regular E p n S P I

end Split

namespace ConductorBands
variable {J : ConductorBands E m ℓ}

namespace SilentBand
variable [Fintype G] {a : ℕ} {Y : ℝ}
  {P : J.SilentBand} {y : Tame.Coordinates p a G Y} {odd : 3 ≤ p.val}
  {X : ℝ} {hG : IsPGroup p.val G} {T : PrimeSet}

namespace Live

variable (h : P.Live y odd X) (ha : P.Anchored y odd hG T X)

include h ha in
theorem prior_bound (r : (J.model y odd).A.PrimeRow) (N : ℕ)
    (hn : N ∣ (J.model y odd).A.completed (J.model y odd).B r) :
    0 < N ∧ (N : ℝ) ≤ X := by
  obtain ⟨_,⟨x,_⟩,_⟩ := ha
  let z : P.Draw y odd := ((r,x.1.2),x.2)
  have hd : N ∣ P.charge y odd z := dvd_mul_of_dvd_left hn _
  have hpos := P.charge_pos y odd z
  exact ⟨Nat.pos_of_dvd_of_pos hd hpos,
    (Nat.cast_le.mpr (Nat.le_of_dvd hpos hd)).trans (h.fits z)⟩

include h ha in
theorem tests (counts : ∀ i, Split.Through F cut S X E p (J.h i) (J.band i)) :
    (J.model y odd).tests F cut S := by
  intro i r N hn safe
  have b := h.prior_bound ha r N hn
  exact counts i N b.1 b.2 safe

end Live
end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Live.prior_bound
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Live.tests
