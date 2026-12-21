import Bridge.PowerSiteMain

/-!
# Endpoint estimates at ordinary marked rational primes

The total count and the width-zero Fourier sum are cumulative, with
one term per full generator. They involve no redraw, retained cochain
or conditional probability. The marked sample and TV normalization
are recovered by the proved finite comparisons.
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

open ECPoints.PowerLocal.Replacement

def tameReading (B : PrimeSet) (z : Nat.Primes × G) : Reading p (k+1) B :=
  if h : orderOf z.2 ∣ z.1.val - 1 then
    fun q => ℓ (Orientation.conductor.factor z.1 z.2 h (loc q.val (frob q.val)))
  else 1

def primeTotal (G : Type) [CommGroup G] [Fintype G] (S : PrimeSet) (D : Subgroup G) (t : ℝ) : ℝ :=
  (Silent.markedBelow S D t).card

def primeMode (S : PrimeSet) (D : Subgroup G) (B : PrimeSet)
    (ψ : Frequency (Reading p (k+1) B)) (t : ℝ) : ℂ :=
  ∑ z ∈ Silent.markedBelow S D t, if MarkedData.width E p z.1 = 0 then
    ψ (Additive.ofMul (tameReading p k ℓ B z)) else 0

theorem tameReading_eq (z : A.Eligible) :
    tameReading p k ℓ U z.val = pairValues E p T hp hG k ℓ φ A z := by
  rw [tameReading,dite_eq_left (A.label_data z).2.2]
  rfl

theorem mode_difference (ψ : Frequency R) :
    primeMode E p k ℓ ({p} ∪ T) C U ψ A.right -
      primeMode E p k ℓ ({p} ∪ T) C U ψ A.left =
        widthSum A.WidthZero (pairValues E p T hp hG k ℓ φ A) ψ := by
  refine (A.width_difference (fun z => ψ (Additive.ofMul (tameReading p k ℓ U z)))).trans ?_
  unfold widthSum
  refine tsum_congr fun z => ?_
  rw [tameReading_eq E p T hp hG k ℓ φ A z.val]

def PrimeErrors (S : PrimeSet) (D : Subgroup G) (B : PrimeSet) (n : ℕ) (c K X t : ℝ) : Prop :=
  |primeTotal G S D t - primeMain t| ≤ K * endpointLoss c X t ∧
  ∀ ψ : Frequency (Reading p (k+1) B),
    ‖primeMode E p k ℓ S D B ψ t - (primeMain t : ℂ) * widthMean (quietMass E p n) ψ‖ ≤
      K * endpointLoss c X t

theorem site_of_primes (hx : 1 < X) {n : ℕ} {c K : ℝ}
    (bounds : ∀ t ∈ ({A.left,A.right} : Finset ℝ),
      PrimeErrors E p k ℓ ({p} ∪ T) C U n c K X t) :
    SiteEstimates E p T hp hG k ℓ φ A n c K 1 := by
  apply site_of_pair
  refine ⟨1,primeMain,primeTotal G ({p} ∪ T) C,primeMode E p k ℓ ({p} ∪ T) C U,
    zero_lt_one,?_,?_,?_,fun t ht => (bounds t ht).1,fun ψ t ht => (bounds t ht).2 ψ⟩
  · rw [one_mul]
    exact A.count_difference
  · intro ψ
    rw [Complex.ofReal_one,one_mul]
    exact mode_difference E p T hp hG k ℓ φ A ψ
  · rw [one_mul]
    exact A.main_growth hx

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.mode_difference
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.site_of_primes
