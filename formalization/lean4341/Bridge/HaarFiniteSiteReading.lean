import Bridge.HaarFiniteActiveFixed
import Bridge.HaarFiniteMarkedRedraw
import Bridge.PowerLocalBoxSilentTV

/-!
# The first silent draw on the actual marked space

Reinsert every excluded factor and project the value of the resulting
marked character on each specified arithmetic Frobenius lift. The
finite population is the image of the first-site fiber in the original
marked space. The order and set of positive-width tests stay fixed.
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
  {δ X : ℝ} (φ : ↥(MarkedSpace G X))
  (A : Box.Silent X (reduced T (markedCoordinates p hp hG φ)) (MarkedData.width E p) C)

abbrev activeSites :=
  candidates (MarkedData.width E p) ℓ (reduced T (markedCoordinates p hp hG φ))

def frobValues (ψ : ↥(MarkedSpace G X)) :
    Reading p (k+1) (activeSites E p T hp hG k ℓ φ) :=
  fun q => ℓ (ψ.val.val (loc q.val (frob q.val)))

def siteReading (y : A.Fiber) :
    Reading p (k+1) (activeSites E p T hp hG k ℓ φ) :=
  frobValues E p T hp hG k ℓ φ (markFiber p T hp hG φ A y)

theorem siteReading_self :
    siteReading E p T hp hG k ℓ φ A ⟨_,A.self_fixed⟩ =
      frobValues E p T hp hG k ℓ φ φ := by
  rw [siteReading,markFiber_self]

theorem siteReading_prob (v : Reading p (k+1) (activeSites E p T hp hG k ℓ φ)) :
    prob (fun y : A.Fiber => siteReading E p T hp hG k ℓ φ A y = v) =
      prob (fun ψ : ↥(Set.range (markFiber p T hp hG φ A)) =>
        frobValues E p T hp hG k ℓ φ ψ.val = v) :=
  markFiber_prob p T hp hG φ A (fun ψ => frobValues E p T hp hG k ℓ φ ψ = v)

theorem siteReading_active (hbad : ∀ r, IsBadPrime E p r → r ∈ ({p} ∪ T : PrimeSet))
    (y : A.Fiber) :
    MarkedData.active E p (ℓ.comp (markFiber p T hp hG φ A y).val.val) \
        (↑({p} ∪ T : PrimeSet) : Set Nat.Primes) =
      ↑(activeSites E p T hp hG k ℓ φ) := by
  rw [active_fixed E p T hp hG k ℓ (φ := φ) hbad A y (markFiber_reads p T hp hG φ A y)]
  exact active_candidates E p T hp hG k ℓ hbad φ

theorem siteReading_inertia (y : A.Fiber) (q : ↥(activeSites E p T hp hG k ℓ φ)) :
    ECPoints.PowerLocal.inertiaImage p k (ℓ.comp (markFiber p T hp hG φ A y).val.val) q.val =
      ECPoints.PowerLocal.inertiaImage p k (ℓ.comp φ.val.val) q.val :=
  candidate_image_fixed E p T hp hG k ℓ A y (markFiber_reads p T hp hG φ A y) q.property

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.siteReading_self
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.siteReading_prob
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.siteReading_active
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.siteReading_inertia
