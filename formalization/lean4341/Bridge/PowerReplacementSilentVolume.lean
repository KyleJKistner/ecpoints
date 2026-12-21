import Bridge.PowerReplacementSilentTally

/-!
# Full and selected volumes are literal weighted sums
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

abbrev totalWidth (j : ℕ) := Margin.volume ℓ (Margin.allWidths E p T) j ⟨X,r.φ⟩
abbrev chosenWidth := Margin.volume ℓ (Margin.retainedWidths E p T) 2 ⟨X,r.φ⟩

def chosenPrimes := Finset.univ.image (Selection.prime E ℓ T X r.t)

theorem mem_chosenPrimes (q : Nat.Primes) :
    q ∈ r.chosenPrimes ℓ ↔ q ∈ r.sites ℓ ∧ Intervals.selected X q ∧ width E p q = 2 := by
  rw [chosenPrimes,Finset.mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    have hw := Selection.wide E ℓ T X r.t i
    have h := (mem_region _ _ _ _ _).mp (Selection.belongs E ℓ T X r.t i)
    exact ⟨(Box.mem_candidates _ _ _ _).mpr
      ⟨by rw [hw]; decide,Selection.active E ℓ T X r.t i⟩,
      ⟨_,Selection.index_mem E ℓ T X r.t i,h.1⟩,hw⟩
  rintro ⟨hq,⟨j,hj,hr⟩,hw⟩
  have hv := ((Box.mem_candidates _ _ _ _).mp hq).2
  have hs := (PowerLocal.Split.value_ne_one_iff r.t q).mp (fun h => hv (by rw [h,map_one]))
  obtain ⟨i,_,hi⟩ := Selection.complete E ℓ T X r.t r.silent.separate hj hs hr hw
    ((Box.mem_candidates _ _ _ _).mp hq).2
  exact ⟨i,Finset.mem_univ _,hi⟩

theorem total_eq (j : ℕ) (hj : 0 < j) :
    ∑ q ∈ (r.sites ℓ).filter (fun q => width E p q = j), r.price ℓ q = r.totalWidth ℓ j := by
  refine r.weight_sum ℓ (fun q => width E p q = j) _ ?_
  exact fun q => Finset.mem_filter.trans (r.test_iff ℓ (fun q => width E p q = j)
    (fun _ h => by rw [h]; exact hj) q)

theorem chosen_eq :
    ∑ q ∈ r.chosenPrimes ℓ, r.price ℓ q = r.chosenWidth ℓ := by
  refine r.weight_sum ℓ (fun q => Intervals.selected X q ∧ width E p q = 2) _ ?_
  exact fun q => (r.mem_chosenPrimes ℓ q).trans (r.test_iff ℓ
    (fun q => Intervals.selected X q ∧ width E p q = 2) (fun _ h => by rw [h.2]; decide) q)

theorem sites_eq :
    ∑ q ∈ r.sites ℓ, r.price ℓ q = r.totalWidth ℓ 1 + r.totalWidth ℓ 2 := by
  rw [← r.total_eq ℓ 1 (by decide),← r.total_eq ℓ 2 (by decide)]
  have h (q : Nat.Primes) (hq : q ∈ r.sites ℓ) :
      width E p q = 1 ∨ width E p q = 2 := by
    have hpos := ((Box.mem_candidates _ _ _ _).mp hq).1
    have := width_le_two E p q
    omega
  let a := (r.sites ℓ).filter (fun q => width E p q = 1)
  let b := (r.sites ℓ).filter (fun q => width E p q = 2)
  have dis : Disjoint a b := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    (by decide : (1:ℕ) ≠ 2) ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have eq : a ∪ b = r.sites ℓ := by
    ext q
    simp only [a,b,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun e => e.elim And.left And.left,fun hq => (h q hq).imp (And.intro hq) (And.intro hq)⟩
  rw [← Finset.sum_union dis, eq]

end Seed
end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.sites_eq
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.chosen_eq
