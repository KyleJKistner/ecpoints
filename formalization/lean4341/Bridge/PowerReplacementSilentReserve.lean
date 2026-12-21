import Bridge.PowerReplacementSilentVolume
import Bridge.HaarFiniteGoodSample

/-!
# Uniform deterministic margin from the prescribed count windows

Write a for the full width-two rate. An error of a/40 still leaves
a/5 times the scale in reserve for every projected inertia type.
One full-image type has weight one.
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

def window (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) :=
  rate E p 0 2 / 40

theorem window_bound {u v s t a : ℝ} (ht : 0 < t)
    (hu : |u / t - 0| < a / 40)
    (hv : |v / t - a| < a / 40)
    (hs : |s / t - 19 * a / 20| < a / 40) :
    a / 5 * t + 3 * (u + v - s) ≤ 2 * s / 3 := by
  have hu' : u < (a / 40) * t := (div_lt_iff₀ ht).mp (by linarith only [(abs_lt.mp hu).2])
  have hv' : v < (a + a / 40) * t := (div_lt_iff₀ ht).mp (by linarith only [(abs_lt.mp hv).2])
  have hs' : (19 * a / 20 - a / 40) * t < s :=
    (lt_div_iff₀ ht).mp (by linarith only [(abs_lt.mp hs).1])
  have ha := lt_of_le_of_lt (abs_nonneg _) hu
  have hat : 0 < a * t := mul_pos (by linarith only [ha]) ht
  linarith only [hu',hv',hs',hat]

theorem reserve_at (g : GoodSample E p T odd hG d ℓ (window E p) C X r.φ)
    (zero : rate E p 0 1 = 0) (ht : 0 < scale X) (D : Subgroup G) (hD : D ∈ Margin.active ℓ) :
    rate E p 0 2 / 5 * scale X +
      3 * (fullNumber E p T D 1 r.φ.val + fullNumber E p T D 2 r.φ.val -
          chosenNumber E p T D 2 X r.φ.val) ≤
      2 * chosenNumber E p T D 2 X r.φ.val / 3 := by
  have h := g.2.2.1 D ((Margin.mem_active ℓ).mp hD).1
  have hu := (h 1 (by decide)).1
  rw [zero] at hu
  exact window_bound ht hu (h 2 (by decide)).1 (h 2 (by decide)).2

include info in
theorem floor : 1 ≤ ∑ D ∈ Margin.active ℓ, Margin.weight ℓ D := by
  have full : C.map ℓ = ⊤ := (C.map ℓ).card_eq_iff_eq_top.mp
    (info.image.trans (Sampling.cyclic_card p (d+1)).symm)
  have hn : C.map ℓ ≠ ⊥ := by
    intro h
    have he := Subgroup.card_eq_one.mpr h
    rw [info.image] at he
    exact (one_lt_pow₀ p.property.one_lt (Nat.succ_ne_zero d)).ne' he
  have mem : C ∈ Margin.active ℓ := (Margin.mem_active ℓ).mpr ⟨info.cyclic_mem,hn⟩
  exact (Margin.weight_one ℓ full).symm.trans_le (Finset.single_le_sum
    (f := Margin.weight ℓ) (fun D _ => (Margin.weight_pos _ _).le) mem)


include info in
theorem reserve (g : GoodSample E p T odd hG d ℓ (window E p) C X r.φ)
    (zero : rate E p 0 1 = 0) (pos : 0 < rate E p 0 2) (ht : 0 < scale X) :
    rate E p 0 2 / 5 * scale X +
      3 * (r.totalWidth ℓ 1 + r.totalWidth ℓ 2 - r.chosenWidth ℓ) ≤
        2 * r.chosenWidth ℓ / 3 := by
  have lower := le_mul_of_one_le_left (show 0 ≤ rate E p 0 2 / 5 * scale X by positivity)
    (floor ℓ info)
  refine le_trans (add_le_add lower (le_refl _)) ?_
  simp only [totalWidth,chosenWidth,Margin.volume,Margin.allWidths,Margin.retainedWidths,
    div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun D hD => ?_
  have hr := mul_le_mul_of_nonneg_left (r.reserve_at ℓ g zero ht D hD) (Margin.weight_pos ℓ D).le
  convert hr using 1 <;> ring

end Seed
end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.window_bound
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.reserve
