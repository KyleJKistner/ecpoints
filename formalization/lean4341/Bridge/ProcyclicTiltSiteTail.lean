import Bridge.ProcyclicTiltSiteLaw
import Bridge.ProcyclicTiltSiteRange

/-!
# Finite width-one tail in the original marked sample

The silent row, numerical test, missing history and discarded outcomes
are all charged in the original probability measure.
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

local notation "V₀" => Original p d π E S hp hG record good

private theorem congr_cap {ι : Type} {m n : Fintype ι} {f : ι → ℝ} {c : ℝ}
    (h : ∑ x ∈ @Finset.univ ι m, f x ≤ @Fintype.card ι m * c) :
    ∑ x ∈ @Finset.univ ι n, f x ≤ @Fintype.card ι n * c := by
  rwa [Subsingleton.elim n m]

include hb in
theorem marked [Nontrivial G] (sur : Function.Surjective π)
    (C : Subgroup G) (δ ε : ℝ) (he : 0 < ε) (n : ℕ) :
    prob (fun y => n ≤ (rank₀) y) ≤
      (8/(3/2)^n + ε) +
      ((prob (fun y => ¬ SiteSuccess E p S hp hG d π C δ ε X y) +
      prob (bad₀)) + prob (fun y => ¬ (V₀) y)) + prob (fun y => ¬ good y) := by
  let fail := fun y => ¬ SiteSuccess E p S hp hG d π C δ ε X y
  let R := fun y => (fail y ∨ (bad₀) y) ∨ ¬ (V₀) y
  let D := {y // ¬ R y}
  have valid (i : D) : SiteSuccess E p S hp hG d π C δ ε X i.val ∧ ¬ (bad₀) i.val ∧
      (V₀) i.val := by
    obtain ⟨h,hy⟩ := not_or.mp i.property
    exact ⟨not_not.mp (not_or.mp h).1,(not_or.mp h).2,not_not.mp hy⟩
  have avail (i : D) : ∃ T : Box.Silent X (reduced S (markedCoordinates p hp hG i.val))
      (MarkedData.width E p) C, siteTV E p S hp hG d π i.val T < ε := by
    obtain ⟨hg,ht⟩ := (valid i).1
    exact ⟨_,ht⟩
  choose draw tvBound using avail
  let F (i : D) := Set.range (markFiber p S hp hG i.val (draw i))
  have same (i j : D) : (F i ∩ F j).Nonempty → F i = F j :=
    range_eq p S hp hG (draw i) (draw j)
  have cover (y) (hy : ¬R y) : ∃ i, y ∈ F i :=
    ⟨⟨y,hy⟩,⟨_,(draw ⟨y,hy⟩).self_fixed⟩, markFiber_self p S hp hG y (draw ⟨y,hy⟩)⟩
  have pr : prob R ≤ (prob fail + prob (bad₀)) + prob (fun y => ¬ (V₀) y) := by
    refine (Tame.prob_cover (Q := fun y => fail y ∨ (bad₀) y) (R := fun y => ¬ (V₀) y)
      (fun _ h => h)).trans ?_
    exact add_le_add_left (Tame.prob_cover (fun _ h => h)) _
  refine (comparison (rank₀) good record n F R same cover
    (show 0 ≤ 8/(3/2:ℝ)^n + ε by positivity) ?_).trans
    (add_le_add_left (add_le_add_right pr _) _)
  intro i
  obtain ⟨K,hn,ho,hm⟩ := local_cap p d π E S hp hG hb i.val (draw i) record good sur R
    (fun y hy => (valid ⟨y,hy⟩).2) (valid i).2.1 (tvBound i) n
  exact ⟨K,hn,ho,congr_cap hm⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.marked
