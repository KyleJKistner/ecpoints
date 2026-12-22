import Bridge.ProcyclicTiltBandsExperiment
import Bridge.CommonHistoryAdaptiveEstimate

/-!
# Joint original-pair failure mass implies the prepared probability target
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
    (d m l M r : ℕ)
    [Fintype ↥(MarkedSpace G X)]

local notation "N₀" => ((m-1) * l * r)
local notation "A₀" => Subtype (fun φ => φ ∈ MarkedSpace G X)
local notation "R₀" => record (X := X) E p k ℓ move T hp hG
local notation "W₀" => bandSwap (X := X) E p k ℓ move T hp hG C (N₀)
local notation "fixed₀" => fun b z => bandSwap_redraw (X := X) E p k ℓ move T hp hG C (N₀) b z
local notation "χ₀" => family E p k hp ℓ
local notation "good₀" => bandGood (X := X) E p k ℓ move T hp hG C hi d m l r
local notation "D₀" => bandExperiment (X := X) E p k ℓ move T hp hG C m l r

/-- All charges are assessed under the original pair weights.
No additional term is needed for failed initial or terminal marginals. -/
theorem band_preparedAt
    (bad : ∀ v, IsBadPrime E p v → v ∈ ({p} ∪ T : PrimeSet))
    {ε : ℝ}
    (charge : (∑ z ∈ Finset.univ.filter (fun z => ¬ (good₀) z), redraw (R₀) z) ≤ ε +
      ∑ w : Target d m, ((w.order * l : ℕ) : ℝ) * (1 - 1 / (2 * (M:ℝ))) ^ r) :
    PreparedAt E p hp k ℓ d m l M r X ε := by
  refine ⟨(A₀) × (A₀),inferInstance,(D₀),
    (fun z => dimension ℓ (χ₀) z.1.val = d),(good₀),
    bandExperiment_initial E p k ℓ move T hp hG C m l r _,
    bandExperiment_prepared E p k ℓ move T hp hG C hi d m l r bad,?_⟩
  apply (bandExperiment_mass E p k ℓ move T hp hG C m l r
    (fun z => ¬ (good₀) z)).trans_le
  convert charge using 1
  exact Finset.sum_congr (by ext z; simp only [Finset.mem_filter]) (fun _ _ => rfl)

end ECPoints.Exclusion.Pair.Sites

#print axioms ECPoints.Exclusion.Pair.Sites.band_preparedAt
