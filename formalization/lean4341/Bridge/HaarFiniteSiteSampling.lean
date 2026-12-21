import Bridge.HaarFiniteMarkedSiteTV

/-!
# From endpoint control outside a negligible event to marked sampling

One fixed subgroup and one cyclotomic level work at every tolerance.
The arithmetic hypothesis is imposed only on the actual good samples,
and is allowed to fail on a set of marked probability tending to zero.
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

variable {G : Type} [CommGroup G] [Fintype G] [Nontrivial G]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    {C : Subgroup G} (hC : C ∈ cyclicSubgroups G)
    {n : ℕ} (order : Nat.card C = p.val^(n+1))


open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
open ECPoints.PowerLocal.Box
attribute [local instance] isGalois_fixedField
variable (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1))))

/-- The arithmetic exception for the restored marked first-site sample. -/
def EndpointFailure (C : Subgroup G) (n : ℕ) (δ c K d X : ℝ)
    (φ : ↥(MarkedSpace G X)) : Prop :=
  ∃ h : GoodSample E p T hp hG k ℓ δ C X φ,
    ¬ SiteEstimates E p T hp hG k ℓ φ (GoodSample.silent E p T hp hG k ℓ h) n c K d

def SiteSuccess (C : Subgroup G) (δ ε X : ℝ) (φ : ↥(MarkedSpace G X)) : Prop :=
  ∃ h : GoodSample E p T hp hG k ℓ δ C X φ,
    siteTV E p T hp hG k ℓ φ (GoodSample.silent E p T hp hG k ℓ h) < ε

theorem marked_site_sampling (hi : (residual E p).IsIrreducible) (hs : Function.Surjective ℓ)
    (hb : ∀ r, IsBadPrime E p r → r ∈ ({p} ∪ T : PrimeSet)) :
    ∃ C ∈ cyclicSubgroups G, C.map ℓ = ⊤ ∧
    ∃ n : ℕ, Nat.card C = p.val^(n+1) ∧ k+1 ≤ n+1 ∧
    ∀ δ c K d : ℝ, 0 < δ → 0 < c → c ≤ 1 / 2 → 0 ≤ K → 0 < d →
      rare (EndpointFailure E p T hp hG k ℓ C n δ c K d) →
      ∀ ε : ℝ, 0 < ε →
        rare (fun X (φ : ↥(MarkedSpace G X)) =>
          ¬SiteSuccess E p T hp hG k ℓ C δ ε X φ) := by
  obtain ⟨C,hC,ht,hgood⟩ := marked_good_sample E p T hp hG k ℓ hi hs
  obtain ⟨n,hn⟩ := Pivot.cyclic_card p C hG hC
  refine ⟨C,hC,ht,n,hn,full_height p hn k ℓ ht,?_⟩
  intro δ c K d hδ hc hc' hK hd hfail ε hε
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun X => by
    have : Finite (Characters G X) := finite_characters p hp hG X
    exact Finite.of_injective _ (markedEquiv p hp hG X).injective
  apply ((hgood δ hδ).union hfail).weaken
  filter_upwards [marked_site_tv E p T hp hG hn k ℓ hi ht hb hc hc' hK hd hε] with X hu
  intro φ h
  by_cases hg : GoodSample E p T hp hG k ℓ δ C X φ
  · exact Or.inr ⟨hg, fun he => h ⟨hg,hu φ (GoodSample.silent E p T hp hG k ℓ hg) hg.1 he⟩⟩
  exact Or.inl hg

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.marked_site_sampling
