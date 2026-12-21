import Bridge.PowerReplacementSilentCredit

/-!
# Exact contribution of the old retained sites

Outside the fixed excluded set, every retained site is active in
the deleted base, with the same inertia as the original mark. The
other sites have probability at most one.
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

def exterior := (I₀) \ (U₀)

theorem exterior_active {q : Nat.Primes} (hq : q ∈ r.exterior ℓ hb expected) :
    q ∈ active E p (A₀).base.seed :=
  ((Removed.kept_iff ℓ (J₁).T r.y E odd q).mp (Finset.mem_sdiff.mp hq).1).resolve_right
    (fun h => (Finset.mem_sdiff.mp hq).2 (hb q h))

theorem exterior_out {q : Nat.Primes} (hq : q ∈ r.exterior ℓ hb expected) :
    q ∉ (J₁).T := by
  have h := r.exterior_active ℓ hb expected hq
  exact fun ht => Removed.unramified ℓ (J₁).T r.y (fun e => h.1 (.inl e)) ht h.2.1

theorem exterior_image {q : Nat.Primes} (hq : q ∈ r.exterior ℓ hb expected) :
    inertiaImage p d (A₀).base.seed q = (r.tag q).map ℓ := by
  have ne : q ≠ p := fun e => (r.exterior_active ℓ hb expected hq).1 (.inl e)
  have hu := (Finset.mem_sdiff.mp hq).2
  have ht := r.exterior_out ℓ hb expected hq
  have hread : Tame.read (Removed.old (J₁).T r.y) q = PowerLocal.Split.value r.t q :=
    (Removed.old_read _ _ ne ht).trans
      (PowerLocal.Split.value_keep T r.y.2 (fun h => hu (Finset.mem_union_right _ h))).symm
  have lc : IsLocallyConstant (Removed.old (J₁).T r.y) :=
    (Tame.wild_lc _).mul (Tame.assemble_lc _)
  rw [r.tag_eq hu,← hread,
    ← Tame.inertia_eq_zpowers_read p q ne hG (Removed.old (J₁).T r.y) lc, Subgroup.map_map]
  rfl

theorem exterior_chance {q : Nat.Primes} (hq : q ∈ r.exterior ℓ hb expected) :
    ((A₀).base.chance q : ℝ) = r.price ℓ q := by
  rw [Assignment.chance,ite_eq_left (r.exterior_active ℓ hb expected hq),
    r.exterior_image ℓ hb expected hq,price,Margin.weight,Sampling.cyclic_card]
  push_cast
  rfl

theorem chance_bound (q : Nat.Primes) : (A₀).base.chance q ≤ 1 := by
  unfold Assignment.chance
  split
  · have h := (inertiaImage p d (A₀).base.seed q).card_le_card_group
    rw [Sampling.cyclic_card] at h
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast h
  · exact zero_le_one

end Seed
end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.exterior_chance
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.chance_bound
