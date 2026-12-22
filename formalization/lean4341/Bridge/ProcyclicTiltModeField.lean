import Bridge.ProcyclicSamplingKernel
import Bridge.ProcyclicSamplingModel
import Bridge.CurveRelative
import Bridge.PowerReplacementModeBounds

/-!
# One Fourier field over the prior character, the old classes and the linear data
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

include lc in
theorem number : NumberField (F₀) := by
  let _ := field_number E p (A₀) z ξ (level_lc p n) lc
  exact Mode.numberField p k T u (L₀)

include hk lc in
theorem galois : IsGalois ℚ (F₀) := by
  let _ := (Record.galois E p ((A₀).prod ξ) z ((level_lc p n).prodMk lc)).2
  exact root_galois _ _ (fun _ h => exposure_le E p (A₀) z ξ (level_lc p n)
    (level_roots p n k hk _ h)) (Mode.radical_pow p k T u) (Mode.radical_ne p k T u)

theorem base_le : (B₀) ≤ (F₀) :=
  (linear_le E p (A₀) z ξ (level_lc p n)).trans (Mode.le_field p k T u (L₀))

include hk lc in
theorem field_power :
    ∃ a ≤ d+1+2*m+k, relativeFinrank (base_le E p d n k T u ξ z) = p.val ^ a := by
  let _ := (cut_galois _ (joint_lc E p (A₀) (level_lc p n))).1
  let _ := field_number E p (A₀) z ξ (level_lc p n) lc
  obtain ⟨a,ha,ea⟩ := overLinear_power E p (A₀) z ξ (level_lc p n) lc
    (d+1) (Sampling.cyclic_card p (d+1))
  obtain ⟨b,hb,eb⟩ := Mode.power p k T u (L₀) n hk (exposure_le E p (A₀) z ξ (level_lc p n))
  rw [Fintype.card_fin] at ha
  refine ⟨a+b,Nat.add_le_add ha hb,?_⟩
  rw [relative_mul (linear_le E p (A₀) z ξ (level_lc p n)) (Mode.le_field p k T u (L₀)),
    ea,eb,pow_add]

include hk lc in
theorem descent {J : IntermediateField ℚ QB} (le : J ≤ (F₀)) (hd : ¬ p.val ∣ finrank ℚ J) :
    J ≤ (B₀) := by
  obtain ⟨_,_⟩ := cut_galois _ (joint_lc E p (A₀) (level_lc p n))
  obtain ⟨a,_,ea⟩ := field_power E p d n k T u ξ z lc hk
  have h := over_mul (bot_le : (⊥ : IntermediateField ℚ QB) ≤ J)
  rw [IntermediateField.finrank_bot,one_mul] at h
  exact prime_to_p_subfield p (bot_le : (⊥ : IntermediateField ℚ QB) ≤ (B₀))
    (base_le E p d n k T u ξ z) bot_le le ⟨a,ea⟩ (by rwa [h])

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.number
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.galois
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.base_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.field_power
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.descent
