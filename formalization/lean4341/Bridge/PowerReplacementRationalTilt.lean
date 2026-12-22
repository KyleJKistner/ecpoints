import Bridge.PowerReplacementRationalSide
import Bridge.PowerReplacementRationalAny

/-!
# Two ordinary fields suffice for each actual width-one Fourier count

No surjectivity or independence of the abelian observations is used.
The prior class tuple can have arbitrary length and linear relations.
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
local notation "Ψ₀" => side p d n k T u ξ hk e test

variable [NumberField (Mode.field p k T u (exposure E p (ECPoints.Curve.Record.level p n) z ξ))]
    [IsGalois ℚ (Mode.field p k T u (exposure E p (ECPoints.Curve.Record.level p n) z ξ))]
local notation "r₀" => (AlgEquiv.restrictNormalHom (F₀) (K₁ := QB) (F := ℚ))
local notation "P₀" => Modes.event E p d n k T u ξ z e test
local notation "O₀" => liftEvent (r₀) (P₀)
local notation "R₀" => MonoidHom.comp (r₀) (MonoidHom.comp
  (Subgroup.subtype (MonoidHom.ker (A₀))) (Subgroup.subtype (MonoidHom.ker (Ψ₀))))

variable (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)


def trial : OrbitTest (O₀) (cost p m test) :=
  anyTest E p n (Ψ₀) z (R₀) (O₀) test
    (restrict_event E p d n k T u ξ z hk hd e test)
    (hidden E p d n k T u ξ z lc hk e test)
    (event_on_side E p d n k T u ξ z lc hk hd e test) hp hi

local notation "Q₀" => trial E p d n k T u ξ z lc hk hd e test hp hi

theorem trial_error (S : Finset Nat.Primes) {P : ℕ} {X t ε : ℝ}
    (hP : 0 < P) (hx : (P : ℝ) ≤ X)
    (hs : Discriminant.radical S (F₀) ∣ P) (ht : 0 ≤ t)
    (h : PairIdeals (F₀) (Q₀) t ε) :
    PrimeError (F₀) (O₀) t
      (2 * cost p m test * (ε + (Real.sqrt t + S.card + Real.log X / Real.log 2))) :=
  pair_error (F₀) (Q₀) S hP hx hs ht
    (liftEvent_stable (r₀) (AlgEquiv.restrictNormalHom_surjective QB)
      (P₀) (Modes.event_stable E p d n k T u ξ z hk e test)) h

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.trial
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.trial_error
