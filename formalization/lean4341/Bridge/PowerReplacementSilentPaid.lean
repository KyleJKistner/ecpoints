import Bridge.PowerReplacementSilentLoad
import Bridge.PowerReplacementSilentReserve

/-!
# Good marked samples pay for the initial rank

For residual image order prime to p we can take a uniform
frequency window of one fortieth of the width-two rate. It is
independent of the abelian group and of the interval estimates.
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

variable (hi : (residual E p).IsIrreducible)
  (hd : ¬ p.val ∣ Nat.card (residual E p).asGroupHom.range)

include hi hd odd in
theorem rate_pos : 0 < rate E p 0 2 := by
  let _ := Record.units_finite p
  rw [(rates_coprime E p 0 odd hi hd).2.1]
  exact one_div_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)

include hi hd info in
theorem paid (g : GoodSample E p T odd hG d ℓ (window E p) C X r.φ)
    (ht : 0 < scale X)
    (bill : (c₃ E p : ℝ) + 3 * (U₀).card ≤ rate E p 0 2 / 5 * scale X) :
    (B₀).fits := by
  have zero := (rates_coprime E p 0 odd hi hd).1
  have h := r.reserve ℓ info g zero (rate_pos (odd := odd) hi hd) ht
  exact r.fits_of_le ℓ hb expected info (by linarith only [bill,h])

include hi hd info in
theorem eventually_fits (odd : 3 ≤ p.val) (hG : IsPGroup p.val G) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop,
      ∀ r : Seed E p odd hG T C X, GoodSample E p T odd hG d ℓ δ C X r.φ →
        ∀ expected : ℕ → ℚ, ((r.data ℓ hb expected).model r.y odd).fits := by
  have pos := rate_pos (odd := odd) hi hd
  have ha : 0 < rate E p 0 2 / 5 := by positivity
  refine ⟨window E p,div_pos pos (by norm_num),?_⟩
  let z := ((c₃ E p : ℝ) + 3 * (U₀).card) / (rate E p 0 2 / 5)
  filter_upwards [scale_top.eventually_gt_atTop 0,scale_top.eventually_ge_atTop z]
    with X hX hz
  intro r g expected
  refine r.paid ℓ hb expected info hi hd g hX ?_
  rw [mul_comm _ (scale X)]
  exact (div_le_iff₀ ha).mp hz

end Seed
end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.paid
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.eventually_fits
