import Bridge.ProcyclicTiltSiteInitial
import Bridge.ProcyclicTiltSiteClip
import Bridge.HaarFiniteSiteSampling

/-!
# Original-cell exposures under the restored first-silent-site law

The only observations used for the comparison itself are the marginal
projected values at the unmasked active sites outside the excluded set.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField


variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ} {C : Subgroup G} (φ : ↥(MarkedSpace G X))
    (A : Box.Silent X (reduced S (markedCoordinates p hp hG φ)) (MarkedData.width E p) C)

local notation "f₀" => markFiber p S hp hG φ A
local notation "J₀" => activeSites E p S hp hG d π φ

open Module
local notation "Q₀" => selected p d π E S hp hG φ
local notation "P₀" => plan p d π E S hp hG φ (↑(Q₀)) (Finset.toList (Q₀))
local notation "W₀" => FixedRow.row E (P₀)
local notation "j₀" => select p d π E S hp hG φ (↑(Q₀)) hb
local notation "r₀" => frobValues E p S hp hG d π φ

open ECPoints.Drift ECPoints.PowerLocal.Conditioning

variable [Fintype ↥(MarkedSpace G X)] {Y : Type}
    (record : ↥(MarkedSpace G X) → Y) (good : ↥(MarkedSpace G X) → Prop)

local notation "rank₀" => markedRank p d π E (X := X)
local notation "bad₀" => rejected p d π E S (fixedCost p E S) (X := X)

/-- The order may be chosen to suit the exposure. All slots are counted. -/
def Original (ψ : ↥(MarkedSpace G X)) : Prop :=
  ∃ t : List ℚ, t.Perm (probabilities p d π E S hp hG ψ) ∧
    Exposure (rank₀) good (t.map lower) (initialRank p d π E S hp hG ψ) (cell record ψ)

local notation "V₀" => Original p d π E S hp hG record good

include hb in
theorem local_cap (sur : Function.Surjective π) (R : ↥(MarkedSpace G X) → Prop)
    (ok : ∀ ψ, ¬ R ψ → ¬(bad₀) ψ ∧ (V₀) ψ)
    (base_ok : ¬(bad₀) φ)
    {ε : ℝ} (dist : siteTV E p S hp hG d π φ A < ε) (n : ℕ) :
    ∃ K : ↥(Set.range (f₀)) → ℝ,
      (∀ y, 0 ≤ K y) ∧
      (∀ y, ¬ R y.val → observable (rank₀) good record n y.val ≤ K y) ∧
      ∑ y, K y ≤ Fintype.card ↥(Set.range (f₀)) * (8/(3/2)^n + ε) := by
  have self : φ ∈ Set.range (f₀) := ⟨⟨_,A.self_fixed⟩,markFiber_self p S hp hG φ A⟩
  let _ : Nonempty ↥(Set.range (f₀)) := ⟨⟨φ,self⟩⟩
  have pay := (first_cost p d π E S hp hG hb φ A sur ⟨φ,self⟩ base_ok).1
  let r := fun y : ↥(Set.range (f₀)) => (r₀) y.val
  refine ⟨fun y => capped (W₀) n ((j₀).read (r y)),
    fun y => (capped_bounds _ _ _).1,?_,?_⟩
  · intro y hy
    obtain ⟨pass,t,perm,exp⟩ := ok y.val hy
    obtain ⟨_,cost,order⟩ := first_cost p d π E S hp hG hb φ A sur y pass
    refine observed_le (rank₀) good record n (W₀) ?_ exp cost
    rwa [order]
  apply capped_tv (W₀) n pay (j₀) r
  rw [← Nat.card_eq_fintype_card,reading_card,Nat.cast_pow,Nat.cast_pow]
  exact dist.le

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.Original
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.local_cap
