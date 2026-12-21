import Bridge.HaarFiniteFirstSilent
import Bridge.PowerLocalBoxReads

/-!
# The fixed set of positive-width projected ramification primes

For any finite exclusion set containing the bad primes, the candidates
in the box equal the actual active set away from that exclusion set.
Their labels and projected inertia orders do not vary on the fiber.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6400

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top

variable {G : Type} [CommGroup G] [Fintype G]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    {C : Subgroup G} (hC : C ∈ cyclicSubgroups G)
    {n : ℕ} (order : Nat.card C = p.val^(n+1))


open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
open ECPoints.PowerLocal.Box
attribute [local instance] isGalois_fixedField
variable (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1))))
   {δ X : ℝ} {φ : ↥(MarkedSpace G X)}

theorem active_candidates
    (hbad : ∀ r, MarkedData.bad E p r → r ∈ ({p} ∪ T : PrimeSet))
    (φ : ↥(MarkedSpace G X)) :
    MarkedData.active E p (ℓ.comp φ.val.val) \ (↑({p} ∪ T : PrimeSet) : Set Nat.Primes) =
      ↑(candidates (MarkedData.width E p) ℓ (reduced T (markedCoordinates p hp hG φ))) := by
  ext q
  change (q ∈ MarkedData.active E p (ℓ.comp φ.val.val) ∧ q ∉ ({p} ∪ T : PrimeSet)) ↔
    q ∈ candidates (MarkedData.width E p) ℓ (reduced T (markedCoordinates p hp hG φ))
  have hr := reads_marked p T hp hG φ
  constructor
  · rintro ⟨hq,hout⟩
    exact (hr.active_iff p k ℓ hG E hbad hout).mp hq
  · intro hq
    have hout := candidate_outside _ _ _ hq
    exact ⟨(hr.active_iff p k ℓ hG E hbad hout).mpr hq,hout⟩

theorem active_fixed
    (hbad : ∀ r, MarkedData.bad E p r → r ∈ ({p} ∪ T : PrimeSet))
    (A : Box.Silent X (reduced T (markedCoordinates p hp hG φ)) (MarkedData.width E p) C)
    (y : A.Fiber) {f : GQ →* G} (r : Reads y.val f) :
    MarkedData.active E p (ℓ.comp f) \ (↑({p} ∪ T : PrimeSet) : Set Nat.Primes) =
      MarkedData.active E p (ℓ.comp φ.val.val) \ (↑({p} ∪ T : PrimeSet) : Set Nat.Primes) := by
  rw [active_candidates E p T hp hG k ℓ hbad φ, ← A.candidates_fixed ℓ y]
  ext q
  change (q ∈ MarkedData.active E p (ℓ.comp f) ∧ q ∉ ({p} ∪ T : PrimeSet)) ↔
    q ∈ candidates (MarkedData.width E p) ℓ y.val
  constructor
  · rintro ⟨hq,hout⟩
    exact (r.active_iff p k ℓ hG E hbad hout).mp hq
  · intro hq
    have hout := candidate_outside _ _ _ hq
    exact ⟨(r.active_iff p k ℓ hG E hbad hout).mpr hq,hout⟩

theorem candidate_image_fixed
    (A : Box.Silent X (reduced T (markedCoordinates p hp hG φ)) (MarkedData.width E p) C)
    (y : A.Fiber) {f : GQ →* G} (r : Reads y.val f) {q : Nat.Primes}
    (hq : q ∈ candidates (MarkedData.width E p) ℓ (reduced T (markedCoordinates p hp hG φ))) :
    ECPoints.PowerLocal.inertiaImage p k (ℓ.comp f) q =
      ECPoints.PowerLocal.inertiaImage p k (ℓ.comp φ.val.val) q := by
  have hout := candidate_outside _ _ _ hq
  have hpS : p ∈ ({p} ∪ T : PrimeSet) := by simp
  rw [r.image p k ℓ hG hpS hout, (reads_marked p T hp hG φ).image p k ℓ hG hpS hout,
    A.candidate_value ℓ y hq]

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.active_candidates
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.active_fixed
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.candidate_image_fixed
