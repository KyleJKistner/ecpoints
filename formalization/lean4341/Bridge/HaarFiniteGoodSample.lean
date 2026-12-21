import Bridge.HaarFiniteOccupiedPivot

/-!
# One common event for all preliminary sampling steps

The omitted mass tends to zero on the original marked space. For every
remaining representative the box law holds for the reduced tame law,
all observed counts have the required accuracy, and a chosen silent site
has full image in the fixed cyclic projection.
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

def GoodSample (δ : ℝ) (C : Subgroup G) (X : ℝ) (φ : ↥(MarkedSpace G X)) : Prop :=
  let x := reduced T (markedCoordinates p hp hG φ)
  BoxReady X x ∧ ProductCell X x ∧
    (∀ D ∈ cyclicSubgroups G, ∀ d ∈ Finset.range 3,
      |fullNumber E p T D d φ.val / scale X - rate E p 0 d| < δ ∧
      |chosenNumber E p T D d X φ.val / scale X - 19 * rate E p 0 d / 20| < δ) ∧
    ∃ i : ↥(occupied X x), PivotSite E p C X x i ∧
      ECPoints.PowerLocal.inertiaImage p k (ℓ.comp φ.val.val) (occupant X x i) = ⊤

theorem marked_good_sample (hi : (residual E p).IsIrreducible) (hs : Function.Surjective ℓ) :
    ∃ C ∈ cyclicSubgroups G, C.map ℓ = ⊤ ∧ ∀ δ : ℝ, 0 < δ →
      rare (fun X (φ : ↥(MarkedSpace G X)) => ¬GoodSample E p T hp hG k ℓ δ C X φ) := by
  obtain ⟨C,hC,ht,hr⟩ := full_pivot E p T hp hG k ℓ hi hs
  refine ⟨C,hC,ht,?_⟩
  intro δ hδ
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun X => by
    have : Finite (Characters G X) := finite_characters p hp hG X
    exact Finite.of_injective _ (markedEquiv p hp hG X).injective
  have hb := marked_box_ready p T hp hG
  have hn := marked_all_counts E p T hp hG hi hδ
  apply (hb.union (hn.union hr)).subset
  intro X φ h
  by_cases b : BoxReady X (reduced T (markedCoordinates p hp hG φ))
  · right
    by_cases n : ∃ D ∈ cyclicSubgroups G, ∃ d ∈ Finset.range 3, CountError E p T δ D d X φ
    · exact Or.inl n
    right
    rintro ⟨q,hq,he⟩
    obtain ⟨i,ei,hs'⟩ := pivot_occupant E p T hp hG hC φ b hq
    apply h
    refine ⟨b,b.product,?_,i,hs',?_⟩
    · intro D hD d hd
      exact ⟨lt_of_not_ge (fun h₁ => n ⟨D,hD,d,hd,Or.inl h₁⟩),
        lt_of_not_ge (fun h₂ => n ⟨D,hD,d,hd,Or.inr h₂⟩)⟩
    · rw [ei]
      exact he
  · exact Or.inl b

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.marked_good_sample
