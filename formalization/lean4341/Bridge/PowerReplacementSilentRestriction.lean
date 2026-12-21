import Bridge.PowerReplacementSilentSites
import Bridge.HaarFiniteSiteReading

/-!
# Full tests and the sites of the first-silent estimate

Only bad and excluded primes are absent from the estimate. Their
number is fixed before choosing the conductor bound. This gives a
uniform bound on the ratio of the two alphabet sizes.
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


open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
variable (x : P.Draw y odd)
  (hG : IsPGroup p.val G) (T : PrimeSet) (φ : ↥(MarkedSpace G X))
  (hb : ∀ r, bad E p r → r ∈ ({p} ∪ T : PrimeSet))
  (eq : φ.val.val = P.assembled y odd x)

local notation "S₁" => ArrayData.sites (RankStratum.A (J.model y odd)) (RankStratum.I (J.model y odd)) (P.core y odd x)
local notation "S₂" => activeSites E p T odd hG d ℓ φ


theorem all_sites (q : Nat.Primes) :
    q ∈ S₁ ↔ q ∈ active E p (ℓ.comp (P.assembled y odd x)) ∨ bad E p q := by
  rw [ArrayData.mem_sites,(P.site_match y odd x).active_eq,Set.mem_union]
  have hk : q ∈ (J.model y odd).I ↔
      q ∈ active E p (J.model y odd).A.base.seed ∨ bad E p q :=
    Removed.kept_iff ℓ J.T y E odd q
  rw [hk]
  tauto

include hb eq in
theorem projected_sites (q : Nat.Primes) :
    q ∈ S₂ ↔ q ∈ S₁ ∧ q ∉ ({p} ∪ T : PrimeSet) := by
  rw [P.all_sites y odd x]
  have h := Set.ext_iff.mp (active_candidates E p T odd hG d ℓ hb φ) q
  rw [eq] at h
  refine h.symm.trans ?_
  exact ⟨fun h => ⟨Or.inl h.1,h.2⟩,
    fun h => ⟨h.1.resolve_right (fun ht => h.2 (hb q ht)),h.2⟩⟩

include hb eq in
theorem site_bound : (S₁).card ≤ ({p} ∪ T : PrimeSet).card + (S₂).card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro q hq
  by_cases hu : q ∈ ({p} ∪ T : PrimeSet)
  · exact Finset.mem_union_left _ hu
  exact Finset.mem_union_right _ ((P.projected_sites y odd x hG T φ hb eq q).mpr ⟨hq,hu⟩)

def slack (p : Nat.Primes) (d : ℕ) (T : PrimeSet) :=
  (p.val^(d+1))^({p} ∪ T : PrimeSet).card

include hb eq in
theorem label_bound :
    Fintype.card ((J.model y odd).A.Values (J.model y odd).I (P.core y odd x)) ≤
      slack p d T * Fintype.card (Sampling.Reading p (d+1) (S₂)) := by
  change Fintype.card (Sampling.Reading p (d+1) (S₁)) ≤ _
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card (α := Sampling.Reading p (d+1) (S₂)),
    Sampling.reading_card,Sampling.reading_card,slack,← pow_add]
  exact Nat.pow_le_pow_right (pow_pos p.property.pos _) (P.site_bound y odd x hG T φ hb eq)

def restrict (hb : ∀ r, bad E p r → r ∈ ({p} ∪ T : PrimeSet))
    (eq : φ.val.val = P.assembled y odd x) :
    (J.model y odd).A.Values (J.model y odd).I (P.core y odd x) →
      Sampling.Reading p (d+1) (S₂) :=
  fun z q => z ⟨q.val,((P.projected_sites y odd x hG T φ hb eq q.val).mp q.property).1⟩

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.projected_sites
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.label_bound
