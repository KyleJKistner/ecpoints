import Bridge.PowerReplacementSilentOld
import Bridge.PowerReplacementSilentRestriction

/-!
# Margin accounting for the original mark

The initial row pays once for the fixed rank and at most once per
excluded prime in the sum of probabilities. Every other prime weight
is accounted exactly, by subtracting the chosen volume from the two
full volumes.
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

theorem disjoint : Disjoint (r.exterior ℓ hb expected) (r.chosenPrimes ℓ) := by
  refine Finset.disjoint_left.mpr fun q he hc => ?_
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
  exact r.exterior_out ℓ hb expected he ((J₁).inside i (Selection.belongs E ℓ T X r.t i))

include info in
theorem partition : r.sites ℓ = r.exterior ℓ hb expected ∪ r.chosenPrimes ℓ := by
  ext q
  have he := (P₁).projected_sites r.y odd (r.draw ℓ hb expected info) hG T r.φ hb
    (r.original ℓ hb expected info).symm q
  rw [ArrayData.mem_sites] at he
  have hc : q ∈ r.chosenPrimes ℓ ↔ q ∈ Set.range (L₀) := by
    simp only [chosenPrimes, Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range]
  have hh : q ∈ Set.range (L₀) → q ∉ U₀ := by
    rintro ⟨i,rfl⟩
    exact PowerLocal.Split.outside _ (Selection.support E ℓ T X r.t i)
  refine he.trans ?_
  change (q ∈ I₀ ∨ q ∈ Set.range (L₀)) ∧ q ∉ U₀ ↔ _
  conv_rhs => rw [Finset.mem_union,exterior,Finset.mem_sdiff,hc]
  tauto

include info in
theorem accounted :
    ∑ q ∈ r.exterior ℓ hb expected, ((A₀).base.chance q : ℝ) =
      r.totalWidth ℓ 1 + r.totalWidth ℓ 2 - r.chosenWidth ℓ := by
  have h := r.sites_eq ℓ
  rw [r.partition ℓ hb expected info,Finset.sum_union (r.disjoint ℓ hb expected),
    r.chosen_eq ℓ] at h
  refine (Finset.sum_congr rfl (fun _ hq => r.exterior_chance ℓ hb expected hq)).trans ?_
  exact eq_sub_of_add_eq h

include info in
theorem other :
    ((∑ q ∈ I₀, (A₀).base.chance q : ℚ) : ℝ) ≤
      r.totalWidth ℓ 1 + r.totalWidth ℓ 2 - r.chosenWidth ℓ + (U₀).card := by
  rw [Rat.cast_sum,← r.accounted ℓ hb expected info,exterior,
    ← Finset.sum_inter_add_sum_sdiff (I₀) (U₀),add_comm]
  refine add_le_add (le_refl _) ?_
  refine (Finset.sum_le_sum (fun q _ =>
    show ((A₀).base.chance q : ℝ) ≤ 1 by exact_mod_cast r.chance_bound ℓ hb expected q)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)


include info in
theorem load :
    ((A₀).base.load (I₀) : ℝ) ≤ (c₃ E p : ℝ) + 3 *
      (r.totalWidth ℓ 1 + r.totalWidth ℓ 2 - r.chosenWidth ℓ + (U₀).card) := by
  have h := (A₀).base.load_le (I₀)
  have hs : (A₀).base.kept ⊆ I₀ := Finset.Subset.refl _
  rw [Assignment.fixedRank_all _ _ hs] at h
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  rw [Rat.cast_add,Rat.cast_natCast,Rat.cast_mul,Rat.cast_ofNat] at hr
  exact hr.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (r.other ℓ hb expected info) (by norm_num)))

include info in
theorem fits_of_le
    (enough : (c₃ E p : ℝ) + 3 *
      (r.totalWidth ℓ 1 + r.totalWidth ℓ 2 - r.chosenWidth ℓ + (U₀).card) ≤
        2 * r.chosenWidth ℓ / 3) : (B₀).fits := by
  apply (Rat.cast_le (K := ℝ)).mp
  exact (r.load ℓ hb expected info).trans (enough.trans_eq (r.credit ℓ hb expected).symm)

end Seed
end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.accounted
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.load
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.fits_of_le
