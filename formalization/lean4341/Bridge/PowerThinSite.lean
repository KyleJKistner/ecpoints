import Bridge.PowerThinScale
import Bridge.PowerReplacementModeCentered
import Bridge.PowerSiteRare

/-!
# The first silent site with the rational prime count as common center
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

variable (A : Box.Silent X (reduced T (markedCoordinates p hp hG φ)) (MarkedData.width E p) C)
local notation "B" => activeSites E p T hp hG k ℓ φ

theorem site_of_counts (enough : Thin.enough X A.first.val) {n : ℕ} {c K : ℝ}
    (bounds : ∀ t ∈ ({A.left,A.right} : Finset ℝ),
      Pivot.PrimeAt E p k ℓ ({p} ∪ T) C B n (primeMass t) (K * Thin.allowance c X t) t) :
    SiteEstimates E p T hp hG k ℓ φ A n c K 1 := by
  apply site_of_pair
  refine ⟨Real.log X, Thin.center X, (fun t => Real.log X * primeTotal G ({p} ∪ T) C t),
    (fun ψ t => (Real.log X : ℂ) * primeMode E p k ℓ ({p} ∪ T) C B ψ t),
    Real.log_pos A.large,?_,?_,?_,?_,?_⟩
  · rw [← mul_sub,primeTotal,primeTotal,A.count_difference]
  · intro ψ
    rw [← mul_sub,mode_difference E p T hp hG k ℓ φ A ψ]
  · rw [one_mul]
    exact Thin.growth A.large enough
  · intro t ht
    exact Thin.scale_error A.large (bounds t ht).1
  · intro ψ t ht
    rw [Thin.center,Complex.ofReal_mul,mul_assoc]
    exact Thin.scale_complex A.large ((bounds t ht).2 ψ)

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.site_of_counts
