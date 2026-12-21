import Bridge.HaarFiniteGoodSample
import Bridge.PowerLocalBoxCandidates

/-!
# Selecting the first silent interval on an actual marked observation

The support bound uses the original cutoff, independently of the
wild and exceptional factors.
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

theorem GoodSample.silent (h : GoodSample E p T hp hG k ℓ δ C X φ) :
    Box.Silent X (reduced T (markedCoordinates p hp hG φ)) (MarkedData.width E p) C := by
  let x := reduced T (markedCoordinates p hp hG φ)
  obtain ⟨b,_,_,i,ht,_⟩ := h
  have ho := occupant_spec X x i
  exact ⟨b.large,b.simple,b.budget,occupant X x i,ho.1,
    ⟨i.val,occupied_subset X x i.property,ho.2⟩,ht⟩

theorem first_full (ht : C.map ℓ = ⊤)
    (A : Box.Silent X (reduced T (markedCoordinates p hp hG φ)) (MarkedData.width E p) C) :
    let q := occupant X (reduced T (markedCoordinates p hp hG φ)) A.first
    pivotAt E p T C X φ.val q ∧
      ECPoints.PowerLocal.inertiaImage p k (ℓ.comp φ.val.val) q = ⊤ := by
  have hq := occupant_pivot E p T hp hG (C := C) φ A.first A.first_type
  exact ⟨hq,Pivot.full p k ℓ hq.2.2 ht⟩

theorem GoodSample.candidate_bound (h : GoodSample E p T hp hG k ℓ δ C X φ) :
    ((candidates (MarkedData.width E p) ℓ
      (reduced T (markedCoordinates p hp hG φ))).card : ℝ) ≤ scale X ^ 2 := by
  exact (Nat.cast_le.mpr (candidates_card_le (MarkedData.width E p) ℓ _)).trans h.1.few

theorem GoodSample.candidate_bound_fixed (h : GoodSample E p T hp hG k ℓ δ C X φ)
    (A : Box.Silent X (reduced T (markedCoordinates p hp hG φ)) (MarkedData.width E p) C)
    (y : A.Fiber) :
    ((candidates (MarkedData.width E p) ℓ y.val).card : ℝ) ≤ scale X ^ 2 := by
  rw [A.candidates_fixed ℓ y]
  exact GoodSample.candidate_bound E p T hp hG k ℓ h

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.GoodSample.silent
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.first_full
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.GoodSample.candidate_bound
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.GoodSample.candidate_bound_fixed
