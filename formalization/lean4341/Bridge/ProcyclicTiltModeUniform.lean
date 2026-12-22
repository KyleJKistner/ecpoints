import Bridge.ProcyclicTiltModeSupport
import Bridge.PowerLOSUniform

/-!
# A single exceptional-support test for all width-one mode fields
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes
open Filter Finset
open scoped Topology Classical



open ECPoints.Curve.Record OAI.NumberTheory.RankCircuits XL North Reef
open ECPoints.Conductor ECPoints.Global.NorthBridge
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Module IntermediateField NumberField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (d n k : ℕ) (T : Finset Nat.Primes) (u : Nat.Primes → ℕ)
    (ξ : GQ →* Sampling.Cyclic p (d+1)) {m : ℕ} (z : Fin m → Cycle E p)

local notation "A₀" => level p n
local notation "B₀" => Kummer.linearField E p n
local notation "L₀" => exposure E p (level p n) z ξ
local notation "F₀" => Mode.field p k T u (exposure E p (level p n) z ξ)

variable (lc : IsLocallyConstant ξ) (hk : k ≤ n+1)

open ECPoints.Exclusion ECPoints.PowerLocal

/-- Closed counts at a single endpoint, for all bounded-degree modes. -/
def Rates (t err : ℝ) : Prop :=
  ∀ u : Nat.Primes → ℕ,
  ∀ [NumberField (Mode.field p k T u (exposure E p (level p n) z ξ))]
    [IsGalois ℚ (Mode.field p k T u (exposure E p (level p n) z ξ))],
    ∀ R : Gal((Mode.field p k T u (exposure E p (level p n) z ξ))/ℚ) → Prop,
      Stable R → PrimeError (Mode.field p k T u (exposure E p (level p n) z ξ)) R t err

theorem uniform {b D : ℕ} (cap : degreeCap E p d b ≤ D) (hp : 3 ≤ p.val)
    (S : Finset Nat.Primes) (W : RationalLaw D) :
    ∀ᶠ X : ℝ in atTop,
    ∀ P : ℕ, 0 < P → (P : ℝ) ≤ X^2 →
      ¬Exclusion.hit (W.family S ((two_le E p d b).trans cap)) (Limits.threshold X) P →
      ∀ t : ℝ, Selected.lower X ≤ t →
      ∀ n < b, ∀ k ≤ n+1, k ≤ d+1 →
      ∀ (T : Finset Nat.Primes) (ξ : GQ →* Sampling.Cyclic p (d+1)),
      IsLocallyConstant ξ → ∀ {m : ℕ}, m ≤ 2 → ∀ z : Fin m → Cycle E p,
      Supported E p d T ξ z S P → Rates E p d n k T ξ z t (W.error t) := by
  have hD := (two_le E p d b).trans cap
  filter_upwards [W.uniform S hD (Kummer.linearField E p)
    (fun j => (Replacement.Split.lower_galois E p j).1)
    (fun j => (Replacement.Split.lower_galois E p j).2) b] with X good
  intro P pos bound safe t ht n hn k hk hd T ξ lc m hm z sup u _ _ R stable
  apply good n hn P pos bound safe t ht _ ((degree E p d n k T u ξ z lc hk hn hm hd).trans cap)
    _ _ R stable
  · intro J le hJ
    exact descent E p d n k T u ξ z lc hk le (by
      rw [hJ]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hp)
  intro J _ le
  exact support E p d n k T u ξ z lc hk hn hm hd cap sup le

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.Rates
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.uniform
