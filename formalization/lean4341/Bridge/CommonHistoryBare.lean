import Bridge.CommonHistoryUniformSlots
import Bridge.CommonHistoryDisjoint
import Bridge.PowerReplacementModeBounds

/-!
# A bare residual test when the prior comparison is uninhabited
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.PairSchedule.Bare
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic hiding Frob


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record

open ECPoints.Global.NorthBridge (Frob)
open ECPoints.PowerLocal.Replacement
open ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Curve
open ECPoints.PowerLocal.Box
open scoped Topology

open ECPoints.PowerLocal ECPoints.Conductor
open ECPoints.Global.NorthBridge (Frob)
open ECPoints.Global.NorthBridge
open FrobeniusAverage
open Marking Packet ECPoints.Statement ECPoints.Global.Prime.Excision
open ECPoints.Curve.Sampling
open ECPoints.PowerLocal.Replacement
open Module IntermediateField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n k : ℕ) (B : Finset Nat.Primes) (hk : k ≤ n)
    (z : B → Multiplicative (ZMod (p.val ^ (k+1))))
    (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)

local notation "Ψ" => Kummer.labels p n (k+1) (Nat.succ_le_succ hk) B
local notation "M₀" => Kummer.linearField E p n
local notation "Z₀" => freeze (p := p) (k := k) B z
local notation "L₀" => MonoidHom.rangeRestrict (special E p n)
local notation "V₀" => MonoidHom.prod (L₀) Ψ
local notation "π₀" => MonoidHom.rangeRestrict (V₀)

include odd hi in
theorem linear_cap (j l d : ℕ) : Nat.card (LinearImage E p n) ≤ recordCap p j l d := by
  rw [linear_card E p n odd hi]
  have h : Nat.card (Delta E p) ≤ Nat.card (History.LinearGroup p) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  apply h.trans
  let f (t : ℕ) (P : Finset (Fin j × Fin l)) :=
    Nat.card (History.LinearGroup p) * p.val ^ P.card *
      Nat.card (ReadRing.Prior (ZMod p.val) (j-1) P) ^ (2*t + t^2)
  have ho : f 0 ∅ = Nat.card (History.LinearGroup p) := by simp [f]
  rw [← ho]
  unfold recordCap
  apply le_trans _ (Nat.le_add_left _ _)
  have hu : f 0 ∅ ≤ ∑ P, f 0 P :=
    Finset.single_le_sum (f := f 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  exact hu.trans (Finset.single_le_sum (f := fun t => ∑ P, f t P)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos _)))

theorem linear_degree :
    finrank ℚ (M₀) = Nat.totient (p.val^(n+1)) * Nat.card (LinearImage E p n) := by
  let _ := (cut_galois _ (level_lc p n)).1
  rw [← over_mul (Kummer.linear_le E p n),relative_index,Subgroup.relIndex,
    ← Kummer.special_ker,Subgroup.index_ker,Record.level_degree,Nat.totient_prime_pow_succ p.property]

theorem cutoff (x y : BaseGal p n) (h : x.val⁻¹*y.val ∈ (M₀).fixingSubgroup) :
    (L₀) x = (L₀) y := by
  apply Subtype.ext
  have he : x⁻¹*y ∈ (special E p n).ker := by
    rw [Kummer.special_ker]
    exact h
  rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at he
  exact he

theorem conj (x y : BaseGal p n) :
    Sampling.Quiet E p n ((L₀) (y⁻¹*x*y)) ↔ Sampling.Quiet E p n ((L₀) x) := by
  rw [quiet_iff,quiet_iff,residual_silent_iff,residual_silent_iff]
  constructor
  · exact fixed_of_conj E p x.val y.val
  · intro h
    change ∀ z, Curve.residual E p (y.val⁻¹*x.val*y.val) z = z → z = 0
    apply fixed_of_conj E p _ y.val⁻¹
    rwa [inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,
      mul_assoc,mul_inv_cancel,mul_one]

def event (t : (V₀).range) : Prop := Sampling.Quiet E p n t.val.1 ∧ t.val.2 = Z₀

theorem event_iff (g : BaseGal p n) :
    event E p n k B hk z ((π₀) g) ↔ Curve.Silent E p g.val ∧ Ψ g = Z₀ :=
  and_congr (quiet_iff E p n g) Iff.rfl

#print axioms linear_cap
#print axioms linear_degree
#print axioms conj

end ECPoints.Conductor.HaarFinite.PairSchedule.Bare
