import Bridge.PowerAssignedProfile
import Bridge.ProcyclicSamplingRandomize
import Bridge.PowerResampleLoss

/-!
# Replacing Frobenius values in the actual local profile

A row fixes the active set and the inertia restrictions. It may retain
more primes than necessary. The label read on each old outcome must be
the final value of its projected character. The replacement distribution
needs no character at the conductor cutoff realizing a new label.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

namespace ECPoints.PowerLocal.Replacement.Assignment
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Global.NorthBridge MarkedData
open ECPoints.Conductor.Primitive ECPoints.Conductor.HaarFinite
open ECPoints.Curve.Sampling

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {k : ℕ}
  (A : Assignment E p k)

def assign (z : Reading p (k+1) A.kept) : Assignment E p k :=
  { A with label := z }

structure Reads (z : Reading p (k+1) A.kept) (χ : ProfileChar p k) : Prop where
  lc : IsLocallyConstant χ
  support : active E p χ = active E p A.seed
  inertia : ∀ (v : A.kept) (g : GLoc v.val), g ∈ North.inertia v.val →
    χ (North.loc v.val g) = A.seed (North.loc v.val g)
  frob : ∀ v, χ (Frob v.val) = z v

theorem reads_profile {z : Reading p (k+1) A.kept} {χ : ProfileChar p k}
    (h : A.Reads z χ) :
    profileOf E p k χ = (A.assign z).retained := by
  refine localProfile_ext h.support ?_
  intro v _ hv
  let i : A.kept := ⟨v,A.covers v hv⟩
  exact withLabel_unique v (z i) A.seed A.lc (χ.comp (North.loc v))
    (h.lc.comp_continuous (continuous_loc v)) (h.inertia i) (h.frob i)

/-- It suffices to know that inertia is unchanged at retained places and
at all good places of positive width. -/
theorem reads_of_inertia {z : Reading p (k+1) A.kept} {χ : ProfileChar p k}
    (lc : IsLocallyConstant χ)
    (hu : ∀ v, v ∈ A.kept ∨ (¬ IsBadPrime E p v ∧ 0 < localWidth E p v) →
      ∀ g ∈ North.inertia v, χ (North.loc v g) = A.seed (North.loc v g))
    (hf : ∀ v : A.kept, χ (Frob v.val) = z v) :
    A.Reads z χ := by
  refine ⟨lc, ?_, fun i => hu i.val (.inl i.property), hf⟩
  ext v
  constructor
  · rintro ⟨hg,hr,hw⟩
    exact ⟨hg,(ramified_iff_of_inertia (q := v) (χ := χ) (ψ := A.seed)
      (hu v (.inr ⟨hg,hw⟩))).mp hr,hw⟩
  · rintro ⟨hg,hr,hw⟩
    exact ⟨hg,(ramified_iff_of_inertia (q := v) (χ := χ) (ψ := A.seed)
      (hu v (.inr ⟨hg,hw⟩))).mpr hr,hw⟩

end ECPoints.PowerLocal.Replacement.Assignment

#print axioms ECPoints.PowerLocal.Replacement.Assignment.reads_profile
#print axioms ECPoints.PowerLocal.Replacement.Assignment.reads_of_inertia
