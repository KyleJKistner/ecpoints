import Bridge.ProcyclicTiltBandsRow
import Bridge.PowerPairWeights
import Bridge.CommonHistoryAdaptiveBandRows

/-!
# The actual paired experiment realizes the common-history rows
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxErrors 3
set_option maxRecDepth 8500

namespace ECPoints.Exclusion.Pair.Sites
open Filter Finset
open scoped Topology Classical


open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame
open ECPoints.PowerLocal.Box
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Global.NorthBridge
set_option synthInstance.maxHeartbeats 320000

variable {G : Type} [CommGroup G] [Fintype G]
  {T : PrimeSet} {X : ℝ} {p : Nat.Primes} {k n : ℕ}


open ECPoints.Curve ECPoints.Global.RelativeVariety Selmer
open scoped ECPoints.Tate Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (move : ℕ → Prop)
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (C : Subgroup G) (hi : (ECPoints.Curve.residual E p).IsIrreducible)
    (d m l r : ℕ)
    [Fintype ↥(MarkedSpace G X)]

local notation "N₀" => ((m-1) * l * r)
local notation "A₀" => Subtype (fun φ => φ ∈ MarkedSpace G X)
local notation "R₀" => record (X := X) E p k ℓ move T hp hG
local notation "W₀" => bandSwap (X := X) E p k ℓ move T hp hG C (N₀)
local notation "fixed₀" => fun b z => bandSwap_redraw (X := X) E p k ℓ move T hp hG C (N₀) b z
local notation "χ₀" => family E p k hp ℓ
local notation "good₀" => bandGood (X := X) E p k ℓ move T hp hG C hi d m l r

/-- The complete original pair sample, before removing any failed rows. -/
def bandExperiment :
    PreBits (MarkedSpace G X) ((A₀) × (A₀)) (TrialSlots m l r → Bool) :=
  experiment (R₀) (W₀) (fixed₀)

local notation "D₀" => bandExperiment (X := X) E p k ℓ move T hp hG C m l r

theorem bandExperiment_matches :
    bandMatches E p k ℓ move T hp hG C m l r (D₀) := by
  intro a good x bits
  exact congrArg Subtype.val
    (bandSwap_row E p k ℓ move T hp hG C m l r bits a good.1 (good.2 move) x)

theorem bandExperiment_initial (P : MarkedExt G → Prop) :
    (D₀).initialLoss P = 0 :=
  initial_zero (R₀) (W₀) (fixed₀) P

theorem bandExperiment_mass (P : (A₀) × (A₀) → Prop) :
    (Support.mass (D₀).weight P : ℝ) =
      ∑ z ∈ Finset.univ.filter P, redraw (R₀) z :=
  cast_mass (R₀) P

theorem bandExperiment_prepared
    (bad : ∀ v, IsBadPrime E p v → v ∈ ({p} ∪ T : PrimeSet)) :
    Prepared ℓ (χ₀) d m l (D₀)
      (fun z => dimension ℓ (χ₀) z.1.val = d) (good₀) :=
  band_prepared E p k ℓ move T hp hG C hi d m l r bad (D₀)
    (bandExperiment_matches E p k ℓ move T hp hG C m l r)

end ECPoints.Exclusion.Pair.Sites

#print axioms ECPoints.Exclusion.Pair.Sites.bandExperiment_matches
#print axioms ECPoints.Exclusion.Pair.Sites.bandExperiment_initial
#print axioms ECPoints.Exclusion.Pair.Sites.bandExperiment_mass
#print axioms ECPoints.Exclusion.Pair.Sites.bandExperiment_prepared
