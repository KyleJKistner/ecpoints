import Bridge.PowerReplacementMarked

/-!
# Recognizing a genuine character by its inertia and Frobenius values

The character may differ from the seed at good primes of width zero.
No freshness or auxiliary conductor conditions are required. Matching
the active and bad profiles identifies the residual spaces for all
masks, including the final space.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}

namespace Assignment

variable (B : Assignment E p d) (α : GQ →* Sampling.Cyclic p (d+1))

structure Agrees : Prop where
  lc : IsLocallyConstant α
  active_eq : active E p α = active E p B.seed
  inertia_eq : ∀ v, v ∈ active E p B.seed ∨ bad E p v →
    ∀ g ∈ inertia v, α (North.loc v g) = B.seed (North.loc v g)
  labels : ∀ v (h : v ∈ active E p B.seed ∨ bad E p v), α (Frob v) = B.label ⟨v,B.covers v h⟩

theorem agrees_of_inertia (lc : IsLocallyConstant α)
    (inertial : ∀ v, bad E p v ∨ 0 < width E p v →
      ∀ g ∈ inertia v, α (North.loc v g) = B.seed (North.loc v g))
    (labels : ∀ v (h : v ∈ active E p B.seed ∨ bad E p v), α (Frob v) = B.label ⟨v,B.covers v h⟩) :
    B.Agrees α := by
  refine ⟨lc,?_,fun v h => inertial v (h.elim (fun e => .inr e.2.2) Or.inl),labels⟩
  ext v
  by_cases h : 0 < width E p v
  · exact transfer_activity E (p := p) (inertial v (.inr h))
  · exact iff_of_false (fun e => h e.2.2) (fun e => h e.2.2)

namespace Agrees
variable {B α} (h : B.Agrees α)
include h

theorem local_eq (v : Nat.Primes) (hv : v ∈ active E p B.seed ∨ bad E p v) :
    α.comp (North.loc v) = withLabel v (B.label ⟨v,B.covers v hv⟩) B.seed :=
  withLabel_unique v _ B.seed B.lc _ (h.lc.comp_continuous (continuous_loc v))
    (h.inertia_eq v hv) (h.labels v hv)

theorem spaces (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) (T : Set Nat.Primes) :
    B.space T = stage E p d α T := by
  obtain ⟨_,β,R⟩ := B.exists_realization odd hi
  have ha : active E p β = active E p α := R.active_eq.trans h.active_eq.symm
  have he (v : Nat.Primes) (hv : v ∈ active E p β ∨ bad E p v) :
      β.comp (North.loc v) = α.comp (North.loc v) := by
    rw [R.active_eq] at hv
    exact (R.local_eq ⟨v,B.covers v hv⟩).trans (h.local_eq v hv).symm
  rw [B.space_eq odd T R]
  apply congrArg (withConditions E p)
  funext v
  rw [stageAt,stageAt,same_localSpace E p v d β R.lc odd α h.lc (Set.ext_iff.mp ha v) (he v)]

theorem intrinsic (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) :
    B.space ∅ = Higher.tupleSel E p d (decoded p d α) :=
  (h.spaces odd hi ∅).trans (stage_end E p d α)

end Agrees
end Assignment
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Assignment.agrees_of_inertia
#print axioms ECPoints.PowerLocal.Replacement.Assignment.Agrees.local_eq
#print axioms ECPoints.PowerLocal.Replacement.Assignment.Agrees.spaces
#print axioms ECPoints.PowerLocal.Replacement.Assignment.Agrees.intrinsic
