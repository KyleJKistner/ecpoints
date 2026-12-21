import Bridge.PowerStageDrop
import Bridge.PowerLocalJump

/-!
# Exact change after removing any one prime from the current mask
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.Global.NorthBridge
open OAI.NumberTheory.RankCircuits.XL North
open Selmer Primitive ContinuousFibre ArithDual ResidualRows
open MarkedData Module
open scoped ECPoints.Tate
set_option synthInstance.maxHeartbeats 275000

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes) (d : ℕ)
    (α : North.GQ →* Multiplicative (ZMod (p.val^(d+1))))
    (lc : IsLocallyConstant α) (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (T : Set Nat.Primes) (hp : p ∉ T)

include lc odd hi hp in
/-- The other places can carry either the actual condition or the unramified one,
provided the prime above p retains its actual condition. -/
theorem masked_perp (hq : q ∈ active E p α) :
    SelfPerp E p q (openImage E p q d α T) := by
  obtain ⟨M⟩ := exists_presentation E p d α odd lc
  let w := M.site q hq
  refine M.image_perp odd hi (fun j => stageAt E p d α T j.val)
    (fun j => stage_perp E p j.val d α lc odd T hp) w _ ?_
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨⟨u,open_outside E p q d α lc odd T M w.property hu⟩,?_,rfl⟩
    exact fun v h => (mem_omitAt E p q d α T u).mp hu v.val
      (fun e => h (Subtype.ext e))
  · rintro ⟨u,hu,rfl⟩
    refine ⟨u.val,(mem_omitAt E p q d α T u.val).mpr ?_,rfl⟩
    intro v hv
    by_cases h : v ∈ M.s
    · exact hu ⟨v,h⟩ (fun e => hv (congrArg Subtype.val e))
    have hb : ¬bad E p v := fun t =>
      t.elim (fun t => h (t.symm ▸ M.hp)) (fun t => t (M.good v h))
    rw [stage_inactive E p v d α lc odd T hb (fun t => h (M.site v t.1.1).property)]
    exact (outside_iff E p u.val).mp u.property v h

include lc odd hi hp in
theorem masked_jump (ht : q ∉ T) (hq : q ∈ retainedEffective E p d α)
    (hw : width E p q = 1) : Jump E p q d α T :=
  jump_of_perp E p q d α lc odd T ht hq hw
    (masked_perp E p q d α lc odd hi T hp hq.1)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.masked_perp
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.masked_jump
