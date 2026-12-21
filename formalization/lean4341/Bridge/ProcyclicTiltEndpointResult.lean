import Bridge.ProcyclicTiltEndpointChecked

/-!
# Two arithmetic exceptions suffice for tightness of the actual marked sample
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval
open Filter Finset
open scoped Topology Classical



open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000

variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))

open ECPoints.Conductor.Primitive ECPoints.Global.RelativeVariety
open ECPoints.PowerLocal.Conditioning

variable (C : Subgroup G) (δ : ℝ) {D c M γ : ℝ}

/-- No estimate is requested on an absent interval, a nondividing
prefix support, or a marked field outside the good set. -/
def Failure (D c M γ X : ℝ) (φ : ↥(MarkedSpace G X)) : Prop :=
  let _ := Tilt.Record.sample p hp hG X
  GoodSample E p S hp hG d π δ C X φ ∧
    Thin.all_occupied X (reduced S (markedCoordinates p hp hG φ)) ∧
    ∃ i, ¬Checked p d π E S hp hG hb (readKey p d π E S hp hG hb φ)
      (own p d π E S hp hG hb φ) i D c M γ

variable [Nontrivial G] (hD : 0 < D) (hc : 0 < c) (hc' : c ≤ 1/2) (hM : 0 ≤ M) (hγ : 0 < γ)

include hD hc hc' hM hγ in
theorem miss_rare (h : rare (Failure p d π E S hp hG hb C δ D c M γ)) :
    rare (Trial.Miss p d π E S hp hG hb C δ) := by
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun X =>
    @Finite.of_fintype _ (Tilt.Record.sample p hp hG X)
  apply ((Thin.marked p S hp hG).union h).weaken
  filter_upwards [eventually_accurate p d S hD hc hc' hM hγ] with X acc
  let _ := Tilt.Record.sample p hp hG X
  intro φ ⟨good,fail⟩
  by_cases th : Thin.all_occupied X (reduced S (markedCoordinates p hp hG φ))
  · right
    refine ⟨good,th,?_⟩
    by_contra! all
    exact fail (fun i => checked p d π E S hp hG hb (readKey p d π E S hp hG hb φ) (own p d π E S hp hG hb φ) good.1 i acc (all i))
  exact Or.inl th

variable (sur : Function.Surjective π) (hi : (residual E p).IsIrreducible)
    (hf : Function.Surjective (residual E p).asGroupHom)

include hD hc hc' hM hγ sur hi hf in
theorem tight (h : rare (Failure p d π E S hp hG hb C δ D c M γ))
    (tv : ∀ ε : ℝ, 0 < ε → rare (fun X (φ : ↥(MarkedSpace G X)) =>
      ¬SiteSuccess E p S hp hG d π C δ ε X φ)) :
    TightAt π (family E p d hp π) :=
  Trial.restricted_tight p d π E S hp hG hb sur hi hf C δ
    (miss_rare p d π E S hp hG hb C δ hD hc hc' hM hγ h) tv

include sur hi hf in
theorem both :
    ∃ C ∈ cyclicSubgroups G, C.map π = ⊤ ∧
    ∃ n : ℕ, Nat.card C = p.val^(n+1) ∧ d+1 ≤ n+1 ∧
    ∀ δ c₀ M₀ γ₀ : ℝ, 0 < δ → 0 < c₀ → c₀ ≤ 1/2 → 0 ≤ M₀ → 0 < γ₀ →
      rare (EndpointFailure E p S hp hG d π C n δ c₀ M₀ γ₀) →
      ∀ D c M γ : ℝ, 0 < D → 0 < c → c ≤ 1/2 → 0 ≤ M → 0 < γ →
      rare (Failure p d π E S hp hG hb C δ D c M γ) →
      TightAt π (family E p d hp π) := by
  obtain ⟨C,hC,full,n,hn,hk,th⟩ := Trial.same_type p d π E S hp hG hb sur hi hf
  refine ⟨C,hC,full,n,hn,hk,?_⟩
  intro δ c₀ M₀ γ₀ hδ hc₀ hc₁ hM₀ hγ₀ silent D c M γ hD hc hc' hM hγ fail
  exact th δ c₀ M₀ γ₀ hδ hc₀ hc₁ hM₀ hγ₀ silent
    (miss_rare p d π E S hp hG hb C δ hD hc hc' hM hγ fail)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.Failure
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.miss_rare
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.tight
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.both
