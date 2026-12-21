import Bridge.HaarFiniteSiteReading

/-!
# Projected Frobenius sampling on the marked first-site fiber

The main theorem below isolates the two raw endpoint estimates and the
counting identities needed to give the total variation bound. All sample
conditions use the same cutoff, including the interval endpoints and
the bound on the number of positive-width tests.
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
  {X : ℝ} (φ : ↥(MarkedSpace G X))
  (A : Box.Silent X (reduced T (markedCoordinates p hp hG φ)) (MarkedData.width E p) C)

def siteTV : ℝ :=
  (∑ v, |prob (fun ψ : ↥(Set.range (markFiber p T hp hG φ A)) =>
      frobValues E p T hp hG k ℓ φ ψ.val = v) -
    1 / ((p.val : ℝ) ^ (k+1)) ^ (activeSites E p T hp hG k ℓ φ).card|) / 2

def SiteEstimates (n : ℕ) (c K d : ℝ) : Prop :=
  ∃ (s : ℝ) (M N : ℝ → ℝ)
    (F : Conductor.Frequency (Reading p (k+1) (activeSites E p T hp hG k ℓ φ)) → ℝ → ℂ),
    0 < s ∧ N A.right - N A.left = s * Nat.card A.Eligible ∧
    (∀ ψ, F ψ A.right - F ψ A.left = (s : ℂ) *
      ∑' y : A.Fiber, ψ (Additive.ofMul (siteReading E p T hp hG k ℓ φ A y))) ∧
    d * (A.right - A.left) / Real.log X ≤ M A.right - M A.left ∧
    (∀ t ∈ ({A.left, A.right} : Finset ℝ), |N t - M t| ≤ K * endpointLoss c X t) ∧
    (∀ ψ, ∀ t ∈ ({A.left, A.right} : Finset ℝ),
      ‖F ψ t - (M t : ℂ) * widthMean (quietMass E p n) ψ‖ ≤ K * endpointLoss c X t)

omit [Fintype G] in
include order in
theorem full_height (ht : C.map ℓ = ⊤) : k+1 ≤ n+1 := by
  rw [← (Pivot.degree_full_iff p k ℓ C).mpr ht]
  exact Pivot.degree_le_height p k ℓ C order

include order in
theorem marked_site_tv (hi : (residual E p).IsIrreducible)
    (ht : C.map ℓ = ⊤) (hb : ∀ r, IsBadPrime E p r → r ∈ ({p} ∪ T : PrimeSet))
    {c K d : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 2) (hK : 0 ≤ K) (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (φ : ↥(MarkedSpace G X))
      (A : Box.Silent X (reduced T (markedCoordinates p hp hG φ)) (MarkedData.width E p) C),
      BoxReady X (reduced T (markedCoordinates p hp hG φ)) →
      SiteEstimates E p T hp hG k ℓ φ A n c K d →
      siteTV E p T hp hG k ℓ φ A < ε := by
  have hk := full_height p order k ℓ ht
  filter_upwards [Box.Silent.tv_from_endpoints E p n (k+1) hk hp hi hc hc' hK hd hε]
    with X hu
  intro φ A hready hs
  obtain ⟨s,M,N,F,hs,hn,hf,hm,hN,hF⟩ := hs
  have e := hu (reduced T (markedCoordinates p hp hG φ)) ℓ A
    (siteReading E p T hp hG k ℓ φ A) s M N F hb hready.few hs hn hf hm hN hF
  unfold siteTV
  simp_rw [← siteReading_prob E p T hp hG k ℓ φ A]
  exact e

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.full_height
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.marked_site_tv
