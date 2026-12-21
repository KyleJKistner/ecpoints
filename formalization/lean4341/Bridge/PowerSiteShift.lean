import Bridge.PowerSiteRestore
import Bridge.HaarFiniteMarkedSiteTV

/-!
# Fourier sums for the single varying tame factor

The fixed part contributes a unit complex phase which fixes the group
main term. This reduction works also for a nontrivial shift and an
empty set of active primes.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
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
    (A : Box.Silent X (reduced T (markedCoordinates p hp hG φ)) (MarkedData.width E p) C)

local notation "U" => activeSites E p T hp hG k ℓ φ
local notation "R" => Reading p (k+1) U

def outsideValues : R :=
  fun q => ℓ (outsideCharacter p T hp hG φ A (loc q.val (frob q.val)))

def pairValues (z : A.Eligible) : R :=
  fun q => ℓ (A.piece z (loc q.val (frob q.val)))

theorem site_product (y : A.Fiber) :
    siteReading E p T hp hG k ℓ φ A y =
      outsideValues E p T hp hG k ℓ φ A * pairValues E p T hp hG k ℓ φ A (A.equiv y).val := by
  funext q
  simp only [siteReading,frobValues,redraw p T hp hG φ A y,MonoidHom.mul_apply,map_mul,
    Pi.mul_apply,outsideValues,pairValues]

theorem sum_product (ψ : Frequency R) :
    (∑' y : A.Fiber, ψ (Additive.ofMul (siteReading E p T hp hG k ℓ φ A y))) =
      ψ (Additive.ofMul (outsideValues E p T hp hG k ℓ φ A)) *
        widthSum A.WidthZero (pairValues E p T hp hG k ℓ φ A) ψ := by
  unfold widthSum
  rw [← A.equiv.tsum_eq,← tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [site_product]
  exact ψ.map_add_eq_mul _ _

def PairEndpoints (n : ℕ) (c K d : ℝ) : Prop :=
  ∃ (s : ℝ) (M N : ℝ → ℝ) (F : Frequency R → ℝ → ℂ),
    0 < s ∧ N A.right - N A.left = s * Nat.card A.Eligible ∧
    (∀ ψ, F ψ A.right - F ψ A.left = (s : ℂ) *
      widthSum A.WidthZero (pairValues E p T hp hG k ℓ φ A) ψ) ∧
    d * (A.right - A.left) / Real.log X ≤ M A.right - M A.left ∧
    (∀ t ∈ ({A.left, A.right} : Finset ℝ), |N t - M t| ≤ K * endpointLoss c X t) ∧
    (∀ ψ, ∀ t ∈ ({A.left, A.right} : Finset ℝ),
      ‖F ψ t - (M t : ℂ) * widthMean (quietMass E p n) ψ‖ ≤ K * endpointLoss c X t)

theorem site_of_pair {n : ℕ} {c K d : ℝ} (h : PairEndpoints E p T hp hG k ℓ φ A n c K d) :
    SiteEstimates E p T hp hG k ℓ φ A n c K d := by
  obtain ⟨s,M,N,F,hs,hn,hf,hm,err,mode⟩ := h
  let b := Additive.ofMul (outsideValues E p T hp hG k ℓ φ A)
  refine ⟨s,M,N,fun ψ t => ψ b * F ψ t,hs,hn,?_,hm,err,?_⟩
  · intro ψ
    rw [← mul_sub,hf,sum_product,mul_left_comm]
  intro ψ t ht
  have fixed : ψ b * ((M t : ℂ) * widthMean (quietMass E p n) ψ) =
      (M t : ℂ) * widthMean (quietMass E p n) ψ := by
    by_cases he : ψ = 0 <;> simp [he,widthMean]
  rw [← fixed,← mul_sub,norm_mul,AddChar.norm_apply,one_mul]
  exact mode ψ t ht

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.sum_product
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.site_of_pair
