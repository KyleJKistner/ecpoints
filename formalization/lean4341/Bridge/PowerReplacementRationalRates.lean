import Bridge.PowerReplacementRationalTilt
import Bridge.ProcyclicTiltModeSupport
import Bridge.ProcyclicTiltFourierPrimes

/-!
# The finite family of exact event estimates

For a fixed choice of the effectiveness and vanishing tests, only the
bounded modes on T and powers 1,p are queried. When the support deleted
from the prime count is used directly, there is no extra logarithmic loss.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs
open Filter
open scoped Topology Classical
open ECPoints.Curve.Record OAI.NumberTheory.RankCircuits XL North Reef
open ECPoints.Exclusion.PrimeIdeals
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Module IntermediateField NumberField
open Modes
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (d n k : ℕ) (T : Finset Nat.Primes) (u : Nat.Primes → ℕ)
    (ξ : GQ →* Sampling.Cyclic p (d+1)) {m : ℕ} (z : Fin m → Cycle E p)
    (lc : IsLocallyConstant ξ) (hk : k ≤ n+1) (hd : k ≤ d+1)
    (e : ℕ) (test : Bool)

local notation "A₀" => ECPoints.Curve.Record.level p n
local notation "F₀" => Mode.field p k T u (exposure E p (ECPoints.Curve.Record.level p n) z ξ)
local notation "χ₀" => Mode.character p k T u n hk
variable (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
local notation "F₁" => fun v => Mode.field p k T v
  (exposure E p (ECPoints.Curve.Record.level p n) z ξ)


def EventRates (t err : ℝ) : Prop :=
  ∀ v : Nat.Primes → ℕ, (∀ q, v q < p.val^k) → (∀ q ∉ T, v q = 0) →
  ∀ [NumberField ((F₁) v)] [IsGalois ℚ ((F₁) v)], ∀ a : ℕ, a = 1 ∨ a = p.val →
    PrimeError ((F₁) v)
      (liftEvent (AlgEquiv.restrictNormalHom ((F₁) v) (K₁ := QB) (F := ℚ))
        (Modes.event E p d n k T v ξ z a test)) t err

def TwoIdeals (t ε : ℝ) : Prop :=
  ∀ v : Nat.Primes → ℕ, (∀ q, v q < p.val^k) → (∀ q ∉ T, v q = 0) →
  ∀ [NumberField ((F₁) v)] [IsGalois ℚ ((F₁) v)], ∀ a : ℕ, a = 1 ∨ a = p.val →
    PairIdeals ((F₁) v) (trial E p d n k T v ξ z lc hk hd a test hp hi) t ε

variable (S : Finset Nat.Primes) {t ε : ℝ}

theorem clean_rates (clean : Fourier.Clean E p d T ξ z S) (ht : 0 ≤ t)
    (h : TwoIdeals E p d n k T ξ z lc hk hd test hp hi t ε) :
    EventRates E p d n k T ξ z test t
      (2 * cost p m test * (ε + (Real.sqrt t + S.card))) := by
  intro v hv hv' _ _ a ha
  have hs : Discriminant.radical S ((F₁) v) ∣ 1 := by
    apply Discriminant.radical_dvd
    intro q hq _
    obtain ⟨hne,good,away,hf,hu⟩ := clean q hq
    exact Modes.unram E p d n k T v ξ z lc hne good away hf hu
  have he := trial_error E p d n k T v ξ z lc hk hd a test hp hi S
    Nat.one_pos (X := 1) (by norm_num) hs ht (h v hv hv' a ha)
  rwa [Real.log_one,zero_div,add_zero] at he

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.EventRates
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.TwoIdeals
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.clean_rates
