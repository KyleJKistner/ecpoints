import Bridge.PowerReplacementRationalMode
import Bridge.PowerReplacementModeUniform

/-!
# Silent pivot estimates from scalar counts in subfields

This version does not need the residual group to have order prime to p.
The progression field and each single-mode field are treated separately.
The error at all modes depends on the ambient degree bound, uniformly in
the cardinality of the radical support.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top
open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
open ECPoints.PowerLocal.Box ECPoints.PowerLocal.Replacement
attribute [local instance] isGalois_fixedField

open ECPoints.Exclusion.PrimeIdeals ECPoints.Curve.Record
open Module NumberField IntermediateField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (k n : ℕ) (B : PrimeSet) (hk : k ≤ n)
    (S : PrimeSet) (covers : ∀ q, MarkedData.bad E p q → q ∈ S)
    {D P : ℕ} (hD : degreeCap E p k n ≤ D) (hP : ∀ q ∈ B, q.val ∣ P)
    {X t ε : ℝ} (hp : 0 < P) (hx : (P : ℝ) ≤ X) (ht : 0 ≤ t)

local notation "L₀" => Kummer.linearField E p n
local notation "F₀" => cut (ECPoints.Curve.Record.level p n)
local notation "B₀" => Real.sqrt t + S.card + Real.log X / Real.log 2

/-- No estimate on any individual Frobenius conjugacy class is assumed. -/
def PivotIdeals (t ε : ℝ) : Prop :=
  (let _ := progress_number p n
   let _ := (cut_galois _ (level_lc p n)).2
   CyclicIdeals (F₀) t ε) ∧
  ∀ u : Nat.Primes → ℕ,
    let _ := mode_number E p k n B u
    let _ := mode_galois E p k n B hk u
    CyclicIdeals (Mode.field p (k+1) B u (L₀)) t ε

include covers hk hD hP hp hx ht

theorem pivot_counts (h : PivotIdeals E p k n B hk t ε) :
    let err := (D : ℝ)^2 * (ε + (B₀))
    ProgressError p n t err ∧ ∀ u : Nat.Primes → ℕ, ModeError E p k n B hk u t err := by
  constructor
  · let _ := progress_number p n
    let _ := (cut_galois _ (level_lc p n)).2
    have le := progression_le E p k n B 0
    have hs := (mode_support E p k n B hk 0 S covers hP hD le).1
    exact prime_error (F₀) S hp hx hs ht ((subfield_bound E p k n B hk 0 le).trans hD)
      h.1 _ (progress_stable p n) identity_generators
  · intro u
    let _ := mode_number E p k n B u
    let _ := mode_galois E p k n B hk u
    let _ : Normal ℚ (Mode.field p (k+1) B u (L₀)) := (mode_galois E p k n B hk u).2
    have hs := (mode_support E p k n B hk u S covers hP hD le_rfl).1
    exact prime_error _ S hp hx hs ht ((degree_le E p k n B hk u).trans hD)
      (h.2 u) _ (event_stable E p k n B hk u) (event_generators E p k n B hk u)

theorem prime_of_ideals {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1))))
    (H : InertiaType ℓ C n k)
    (pos : ∀ v ∈ B, 0 < MarkedData.width E p v)
    (away : ∀ v ∈ B, v ∉ S) (odd : 3 ≤ p.val)
    (h : PivotIdeals E p k n B hk t ε) :
    PrimeAt E p k ℓ S C B n (primeMass t)
      (cost p n * ((D : ℝ)^2 * (ε + (B₀)) + S.card)) t := by
  obtain ⟨h₁,h₂⟩ := pivot_counts E p k n B hk S covers hD hP hp hx ht h
  exact prime_of_galois E p k n B hk S covers pos away odd ht ℓ H h₁ h₂

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.pivot_counts
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.prime_of_ideals
