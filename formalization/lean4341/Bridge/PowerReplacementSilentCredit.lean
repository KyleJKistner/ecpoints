import Bridge.PowerReplacementSilentVolume

/-!
# Exact weighted credit of the occupied width-two positions

The projected order alone determines the fraction. The full order
still determines the allowed varying primes.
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

namespace Seed
variable [Fintype G] {odd : 3 ≤ p.val} {hG : IsPGroup p.val G} {T : PrimeSet}
  {C : Subgroup G} {X : ℝ} (r : Seed E p odd hG T C X)
  (ℓ : G →* Sampling.Cyclic p (d+1))
  (hb : ∀ q, bad E p q → q ∈ ({p} ∪ T : PrimeSet))
  (expected : ℕ → ℚ) {n : ℕ} (info : InertiaType ℓ C n d)

local notation "P₁" => pivot r ℓ hb expected info
local notation "J₁" => data r ℓ hb expected

open ECPoints.Curve.Sampling.Moments.Counts
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
local notation "U₀" => (Singleton.singleton p ∪ T : PrimeSet)

local notation "B₀" => ConductorBands.model (J₁) (y r) odd
local notation "A₀" => RankStratum.A (B₀)
local notation "I₀" => RankStratum.I (B₀)
local notation "L₀" => Selection.prime E ℓ T X (t r)

theorem prime_inj : Function.Injective (L₀) :=
  (Box.occupant_injective X r.t r.silent.large).comp
    (Selection.index_strict E ℓ T X r.t).injective

theorem rho (i : Fin (r.count ℓ)) :
    ((A₀).rho i : ℝ) = r.price ℓ ((L₀) i) := by
  have ht : r.tag ((L₀) i) = (J₁).sub i :=
    r.tag_eq (PowerLocal.Split.outside _ (Selection.support E ℓ T X r.t i))
  have hn : Nat.card (((J₁).sub i).map ℓ) = p.val^((J₁).n i+1) := ((J₁).info i).image
  change (((p.val : ℚ)^((J₁).n i+1) / (p.val : ℚ)^(d+1) : ℚ) : ℝ) = _
  rw [price,Margin.weight,ht,hn,Sampling.cyclic_card]
  push_cast
  rfl

theorem attended : ((∑ i, (A₀).rho i : ℚ) : ℝ) = r.chosenWidth ℓ := by
  rw [← r.chosen_eq ℓ,chosenPrimes, Finset.sum_image (r.prime_inj ℓ).injOn,Rat.cast_sum]
  exact Finset.sum_congr rfl (fun i _ => r.rho ℓ hb expected i)

theorem credit : ((A₀).credit : ℝ) = 2 * r.chosenWidth ℓ / 3 := by
  rw [ArrayData.credit,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_ofNat,
    r.attended ℓ hb expected]

end Seed
end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.attended
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.credit
