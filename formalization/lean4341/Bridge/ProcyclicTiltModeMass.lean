import Bridge.ProcyclicTiltModeLift

/-!
# Compare the proportion in the full reading group with the absolute Galois event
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

variable (e : ℕ) (test : Bool)

variable [Normal ℚ (Mode.field p k T u (exposure E p (level p n) z ξ))]
local notation "r₀" => (AlgEquiv.restrictNormalHom (F₀) (K₁ := QB) (F := ℚ))
local notation "P₀" => event E p d n k T u ξ z e test
local notation "O₀" => liftEvent (r₀) (P₀)

local notation "D₀" => Data E p n ξ k hk T z
local notation "R₀" => reads E p n ξ k hk T z
local notation "Z₀" => allZero E p n ξ k hk T z
local notation "V₀" => Reading p k T
local notation "J₀" => Joint E p n k hk T

def reading (x : Data E p n ξ k hk T z) : Reading p k T :=
  decode p k T x.val.2.2

def checked (x : Data E p n ξ k hk T z) : Prop :=
  width p (action E p (A₀) z (sides p n ξ k hk T) x) = 1 ∧
    (test = true → Effective p (d+1) k x.val.2.1 ∧ (Z₀) x)

local notation "Y₀" => reading E p d n k T ξ z hk
local notation "C₀" => checked E p d n k T ξ z hk test

theorem checked_read (g : (level p n).ker) :
    (C₀) ((R₀) g) ↔ width p (residual E p g.val) = 1 ∧ gate E p d k ξ z test g.val := by
  unfold checked gate allZero reads
  rw [zeroTest_qmap]
  rfl

theorem finite_data : Finite (D₀) :=
  recorded_finite E p (A₀) z (sides p n ξ k hk T)

include lc hk in
theorem event_mass [FiniteDimensional ℚ (Mode.field p k T u (exposure E p (level p n) z ξ))]
    (P : Reading p k T → Prop)
    (transfer : ∀ g : BaseGal p n, P (decode p k T (Kummer.labels p n k hk T g)) ↔
      Mode.value p k T u g.val ^ e = 1) :
    portionOf (O₀) =
      portionOf (fun x : D₀ => (C₀) x ∧ P ((Y₀) x)) /
        (Nat.card (ZMod (p.val ^ (n+1)))ˣ : ℝ) := by
  let _ := finite_data E p d n k T ξ z hk
  refine relative_portion (A₀) (level_onto p n) (r₀)
    (AlgEquiv.restrictNormalHom_surjective QB) (R₀)
    (qmap_onto E p (A₀) z _) (below E p d n k T u ξ z lc)
    (above E p d n k T u ξ z lc hk) (O₀) _ ?_ ?_
  · intro g h
    exact ((absolute E p d n k T u ξ z lc e test g).mp h).1.1
  intro g
  rw [absolute E p d n k T u ξ z lc,event,checked_read,MonoidHom.mem_ker.mp g.property,
    and_iff_right rfl,and_comm]
  exact and_congr Iff.rfl (transfer (toBase p n g)).symm

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.checked_read
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.finite_data
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.event_mass
