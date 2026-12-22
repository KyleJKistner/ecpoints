import Bridge.ProcyclicTiltModeField
import Bridge.ProcyclicTiltModeRestriction

/-!
# Conjugation invariance for both Ramanujan terms and both old-class tests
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

def gate (g : GQ) : Prop :=
  test = true → Effective p (d+1) k (ξ g) ∧ Vanish E p z g

def event (g : GQ) : Prop :=
  ((A₀) g = 1 ∧ Mode.value p k T u g ^ e = 1) ∧
  width p (residual E p g) = 1 ∧ gate E p d k ξ z test g

local notation "P₀" => event E p d n k T u ξ z e test
local notation "v₀" => Mode.radical p k T u

theorem root_fixed (g : GQ) :
    ((A₀) g = 1 ∧ Mode.value p k T u g ^ e = 1) ↔
      g ∈ (withRoot (cut (A₀)) ((v₀)^e)).fixingSubgroup := by
  rw [fixing_root,cut_fixing _ (level_lc p n),MonoidHom.mem_ker,Mode.value_eq,div_pow,
    div_eq_iff (pow_ne_zero _ (Mode.radical_ne p k T u)),one_mul,map_pow]

include hk in
theorem event_stable : Stable (P₀) := by
  intro a b
  rw [event,event,root_fixed,root_fixed]
  refine and_congr ?_ (and_congr ?_ ?_)
  · let _ := (cut_galois _ (level_lc p n)).2
    have hv : ((v₀) ^ e) ^ (p.val ^ k) = ((Mode.radicand T u ^ e : ℕ) : QB) := by
      rw [pow_right_comm,Mode.radical_pow,Nat.cast_pow]
    have hn := (InfiniteGalois.normal_iff_isGalois
      (withRoot (cut (A₀)) ((v₀)^e))).mpr
        (root_galois _ _ (level_roots p n k hk) hv (pow_ne_zero _ (Mode.radical_ne p k T u)))
    constructor
    · intro h
      simpa only [mul_assoc,mul_inv_cancel,inv_mul_cancel,mul_one,one_mul,
        mul_inv_cancel_left] using hn.conj_mem _ h b
    · intro h
      simpa only [inv_inv] using hn.conj_mem _ h b⁻¹
  · change width p ((residual E p).asGroupHom (b⁻¹ * a * b)).val = 1 ↔
      width p ((residual E p).asGroupHom a).val = 1
    rw [map_mul,map_mul,map_inv,conj_width]
  · have eq : ξ (b⁻¹*a*b) = ξ a := by
      rw [map_mul,map_mul,map_inv,mul_comm _ (ξ a),mul_assoc,inv_mul_cancel,mul_one]
    have h := vanish_conj E p z b⁻¹ a
    rw [inv_inv] at h
    rw [gate,gate,eq,h]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.root_fixed
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.event_stable
