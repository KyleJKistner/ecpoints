import Bridge.PowerReplacementPrimeError
import Bridge.PowerSiteRare

/-!
# A family of ordinary prime counts for each inertia height

No Fourier tests or marked generators occur in this hypothesis. The same
prime estimates apply to all full inertia subgroups of the same order.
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

open Selmer.Support ECPoints.PowerLocal.Replacement
variable {V : Type*} {good : ℕ → Prop} (F : BadFields V good) (cut : ℝ → ℕ)

def SingleFamily (n : ℕ) (hk : k ≤ n) (c K X : ℝ) : Prop :=
  ∀ B : PrimeSet, (∀ q ∈ B, q ∉ ({p} ∪ T : PrimeSet) ∧ 0 < MarkedData.width E p q) →
  (B.card : ℝ) ≤ scale X ^ 2 → ((∏ q ∈ B, q.val : ℕ) : ℝ) ≤ X →
  ¬ Exclusion.hit F (cut X) (∏ q ∈ B, q.val) →
  ∀ i ∈ Intervals.indices X, ∀ t ∈ ({Intervals.a X i,Intervals.b X i} : Finset ℝ),
    Pivot.SingleErrors E p k ({p} ∪ T) n B hk c K X t

include hp in
theorem primes_of_single {n : ℕ} {c K : ℝ} (hk : k ≤ n)
    (H : InertiaType ℓ C n k)
    (est : SingleFamily E p T k F cut n hk c K X) :
    PrimeEstimates E p T k ℓ F cut C n c (Pivot.cost p n * K) X := by
  intro B pos few bound safe i hi t ht
  exact Pivot.prime_errors E p k ℓ ({p} ∪ T) n B H hk
    (fun q hq => (pos q hq).2) hp (est B pos few bound safe i hi t ht)

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.primes_of_single
