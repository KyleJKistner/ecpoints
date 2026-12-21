import Bridge.PowerSiteSupport
import Bridge.HaarFiniteSiteSampling

/-!
# From a uniform estimate off one exceptional set to the actual marked law

The choice of active sites and interval may depend on the entire
marked character. The exclusion is charged once to the original
conductor. No union over potential active supports is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 130000

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top
open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
open ECPoints.PowerLocal.Box
attribute [local instance] isGalois_fixedField

variable {G : Type} [CommGroup G] [Fintype G]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    {C : Subgroup G}
    (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1))))
    {X : ℝ} (φ : ↥(MarkedSpace G X))

open Selmer.Support
variable {V : Type*} {good : ℕ → Prop} (F : BadFields V good) (cut : ℝ → ℕ)

/-- Raw estimates on the finite geometric grid for admissible active sites. -/
def PrimeEstimates (D : Subgroup G) (n : ℕ) (c K X : ℝ) : Prop :=
  ∀ B : PrimeSet, (∀ q ∈ B, q ∉ ({p} ∪ T : PrimeSet) ∧ 0 < MarkedData.width E p q) →
  (B.card : ℝ) ≤ scale X ^ 2 → ((∏ q ∈ B, q.val : ℕ) : ℝ) ≤ X →
  ¬ Exclusion.hit F (cut X) (∏ q ∈ B, q.val) →
  ∀ i ∈ Intervals.indices X, ∀ t ∈ ({Intervals.a X i,Intervals.b X i} : Finset ℝ),
    PrimeErrors E p k ℓ ({p} ∪ T) D B n c K X t

variable [Nontrivial G]

theorem site_rare {n : ℕ} {c K : ℝ} (δ : ℝ) (htop : Tendsto cut atTop atTop)
    (est : ∀ᶠ X : ℝ in atTop, PrimeEstimates E p T k ℓ F cut C n c K X) :
    rare (EndpointFailure E p T hp hG k ℓ C n δ c K 1) := by
  let _ : ∀ X, Finite ↥(MarkedSpace G X) := fun X =>
    markedSpace_finite (HaarFinite.Patching.marked_kw p hp hG) X
  apply (Exclusion.rare_marked F p hp hG cut htop).weaken
  filter_upwards [est] with X h
  intro φ hφ
  obtain ⟨hs,hfail⟩ := hφ
  by_contra hf
  let B := activeSites E p T hp hG k ℓ φ
  have safe : ¬ Exclusion.hit F (cut X) (∏ q ∈ B, q.val) := by
    rintro ⟨u,hb,hd,hq⟩
    exact hf ⟨u,hb,hd,hq.trans (active_product_dvd E p T hp hG k ℓ φ)⟩
  let A := GoodSample.silent E p T hp hG k ℓ hs
  apply hfail
  apply site_of_primes E p T hp hG k ℓ φ A hs.1.large
  exact h B (active_widths E p T hp hG k ℓ φ)
    (GoodSample.candidate_bound E p T hp hG k ℓ hs)
    (active_product_le E p T hp hG k ℓ φ) safe A.first.val
    (Box.occupied_subset _ _ A.first.property)

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.site_rare
