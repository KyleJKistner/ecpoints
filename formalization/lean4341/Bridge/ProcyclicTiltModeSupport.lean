import Bridge.ProcyclicTiltModeField

/-!
# Support and degree uniformly in every frequency of the actual marks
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

/-- A single bound covers the denominator and the old-class tests. -/
def degreeCap (b : ℕ) : ℕ :=
  max 2 ((∑ j ∈ Finset.range b, finrank ℚ (Kummer.linearField E p j)) *
    p.val ^ (d+1+4+(d+1)))

theorem two_le (b : ℕ) : 2 ≤ degreeCap E p d b := le_max_left _ _

include hk lc in
theorem degree {b : ℕ} (hn : n < b) (hm : m ≤ 2) (hd : k ≤ d+1) :
    finrank ℚ (F₀) ≤ degreeCap E p d b := by
  obtain ⟨a,ha,ea⟩ := field_power E p d n k T u ξ z lc hk
  rw [← over_mul (base_le E p d n k T u ξ z),ea]
  refine le_trans (Nat.mul_le_mul ?_ ?_) (le_max_right _ _)
  · exact Finset.single_le_sum (f := fun j => finrank ℚ (Kummer.linearField E p j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)
  exact Nat.pow_le_pow_right p.property.pos (by omega)

include lc in
theorem unram [NumberField (Mode.field p k T u (exposure E p (level p n) z ξ))]
    {q : Nat.Primes} (hne : q ≠ p) (hq : Ramification.Good E q) (away : q ∉ T)
    (hf : ∀ g ∈ inertia q, ξ (loc q g) = 1)
    (hu : ∀ i, UnramClass E p q (z i)) : Unram (F₀) q := by
  let _ := field_number E p (A₀) z ξ (level_lc p n) lc
  exact Mode.unram p k T u (L₀) q hne away
    (field_unram E p z ξ lc n q hne hq hf
      (fun i => (restrictAt_unramified E p q (z i)).mpr (hu i)))

/-- The same integer controls the allowed exceptional divisors for every
frequency, test and position. The retained sites may include bad places. -/
def Supported (S : Finset Nat.Primes) (P : ℕ) : Prop :=
  ∀ q ∉ S, ¬ q.val ∣ P → q ≠ p ∧ Ramification.Good E q ∧ q ∉ T ∧
    (∀ g ∈ inertia q, ξ (loc q g) = 1) ∧ ∀ i, UnramClass E p q (z i)

include lc hk in
theorem support {b : ℕ} (hn : n < b) (hm : m ≤ 2) (hd : k ≤ d+1) {D : ℕ}
    (cap : degreeCap E p d b ≤ D) {S : Finset Nat.Primes} {P : ℕ}
    (sup : Supported E p d T ξ z S P)
    {J : IntermediateField ℚ QB} [NumberField J] (le : J ≤ (F₀)) :
    Discriminant.radical S J ∣ P ∧
    (discr J).natAbs ≤ (D.factorial * ∏ q ∈ S, q.val)^D * (Discriminant.radical S J)^D := by
  let _ := number E p d n k T u ξ z lc
  apply Discriminant.subfield S J (F₀) (inclusion le)
    ((degree E p d n k T u ξ z lc hk hn hm hd).trans cap)
  intro q hq hx
  obtain ⟨ne,good,away,hf,hu⟩ := sup q hq hx
  exact unram E p d n k T u ξ z lc ne good away hf hu

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.two_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.degree
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.unram
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.support
