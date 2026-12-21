import Bridge.PowerReplacementSilentSeed
import Bridge.ProcyclicMarginsMarked
import Bridge.ProcyclicTiltMarked

/-!
# Weights of the original and selected marked primes

Both the conductor cell and the margin estimates refer to the same
full inertia subgroup. A single weighted count identity suffices for
all positive-width tests away from the fixed exceptional set.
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

abbrev sites := Box.candidates (width E p) ℓ r.t
abbrev tag := Tilt.inertiaType r.φ.val

def price (q : Nat.Primes) := Margin.weight ℓ (r.tag q)

theorem tag_eq {q : Nat.Primes} (hq : q ∉ U₀) :
    r.tag q = Subgroup.zpowers (PowerLocal.Split.value r.t q) :=
  Tame.marked_reduced_inertia p T odd hG r.φ hq

theorem tag_active {q : Nat.Primes} (hq : q ∈ r.sites ℓ) :
    r.tag q ∈ Margin.active ℓ := by
  have hu := Box.candidate_outside _ _ _ hq
  have ha := (Box.mem_candidates _ _ _ _).mp hq
  have hc := of_projected hG _ ha.2
  rw [r.tag_eq hu, Margin.mem_active,MonoidHom.map_zpowers]
  exact ⟨hc.cyclic_mem,mt Subgroup.zpowers_eq_bot.mp ha.2⟩

theorem test_iff (test : Nat.Primes → Prop)
    (pos : ∀ q, test q → 0 < width E p q) (q : Nat.Primes) :
    (q ∈ r.sites ℓ ∧ test q) ↔
      q ∉ U₀ ∧ test q ∧ r.tag q ∈ Margin.active ℓ := by
  refine ⟨fun ⟨hq,ht⟩ => ⟨Box.candidate_outside _ _ _ hq,ht,r.tag_active ℓ hq⟩,?_⟩
  rintro ⟨hq,ht,hD⟩
  refine ⟨(Box.mem_candidates _ _ _ _).mpr ⟨pos q ht,?_⟩,ht⟩
  have hn := ((Margin.mem_active ℓ).mp hD).2
  rw [r.tag_eq hq,MonoidHom.map_zpowers] at hn
  exact fun e => hn (by rw [e,Subgroup.zpowers_one_eq_bot])


theorem weight_sum (test : Nat.Primes → Prop) (W : PrimeSet)
    (mem : ∀ q, q ∈ W ↔ q ∉ U₀ ∧ test q ∧ r.tag q ∈ Margin.active ℓ) :
    ∑ q ∈ W, r.price ℓ q =
      ∑ D ∈ Margin.active ℓ, Margin.weight ℓ D * Tame.inertiaCount (U₀) D test r.φ.val := by
  have hh : (↑W : Set Nat.Primes).MapsTo r.tag (↑(Margin.active ℓ) : Set (Subgroup G)) :=
    fun q hq => ((mem q).mp hq).2.2
  rw [← Finset.sum_fiberwise_of_maps_to hh]
  refine Finset.sum_congr rfl fun D hD => ?_
  let I := W.filter (fun q => r.tag q = D)
  have e (q : Nat.Primes) :
      (q ∉ U₀ ∧ test q ∧ r.tag q = D) ↔ q ∈ I := by
    rw [Finset.mem_filter,mem]
    exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.symm ▸ hD⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2.1,h.2⟩⟩
  have hcard : Tame.inertiaCount (U₀) D test r.φ.val = (I.card : ℝ) :=
    congrArg (fun a : ℕ => (a : ℝ)) ((Nat.card_congr (Equiv.subtypeEquivRight e)).trans
      ((Nat.card_eq_fintype_card (α := ↥I)).trans (Fintype.card_coe I)))
  rw [hcard,mul_comm,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun q hq => congrArg (Margin.weight ℓ) (Finset.mem_filter.mp hq).2

end Seed
end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.test_iff
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.weight_sum
