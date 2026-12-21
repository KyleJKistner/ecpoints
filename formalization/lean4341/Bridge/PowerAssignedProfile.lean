import Bridge.PowerReplacementHistory
import Bridge.PowerProfile
import Bridge.HaarFiniteProfile

/-!
# Computing the final profile from the assigned labels

The auxiliary silent prime realizes the global character. No choice of
that prime is needed to read the profile or the final residual space.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8200

namespace ECPoints.PowerLocal.Replacement.Assignment
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Global.NorthBridge MarkedData
open ECPoints.Conductor.Primitive ECPoints.Conductor.HaarFinite

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {k : ℕ}
  (A : Assignment E p k) (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)

def retained : LocalProfile E p k where
  active := active E p A.seed
  chars v h := withLabel v (A.label ⟨v,A.covers v h⟩) A.seed

theorem retained_frob (v : Nat.Primes) (h : v ∈ A.retained.active ∨ IsBadPrime E p v) :
    A.retained.chars v h (North.frob v) = A.label ⟨v,A.covers v h⟩ :=
  withLabel_frob v _ A.seed

theorem retained_eq {q : Nat.Primes} {β : ProfileChar p k}
    (r : Replacement.Realized E p k A.kept A.label A.seed q β) :
    profileOf E p k β = A.retained := by
  refine localProfile_ext r.active_eq ?_
  intro v _ hv
  exact r.local_eq ⟨v,A.covers v hv⟩

include odd hi in
theorem retained_space :
    fromProfile E p k A.retained = A.space ∅ := by
  obtain ⟨q,β,r⟩ := A.exists_realization odd hi
  rw [← A.retained_eq r,subgroup E p k odd β r.lc,A.final_eq odd r]
  rfl

include odd hi in
theorem retained_dim :
    profileDim E p k A.retained = Module.finrank (ZMod p) (A.space ∅) := by
  rw [profileDim,A.retained_space odd hi]

theorem unchanged (h : ∀ i, A.label i = A.seed (Frob i.val)) :
    profileOf E p k A.seed = A.retained := by
  refine localProfile_ext rfl ?_
  intro v _ hv
  exact withLabel_unique v _ A.seed A.lc _
    (A.lc.comp_continuous (continuous_loc v)) (fun _ _ => rfl) (h ⟨v,A.covers v hv⟩).symm

end ECPoints.PowerLocal.Replacement.Assignment

#print axioms ECPoints.PowerLocal.Replacement.Assignment.retained_eq
#print axioms ECPoints.PowerLocal.Replacement.Assignment.retained_space
#print axioms ECPoints.PowerLocal.Replacement.Assignment.retained_dim
#print axioms ECPoints.PowerLocal.Replacement.Assignment.unchanged
