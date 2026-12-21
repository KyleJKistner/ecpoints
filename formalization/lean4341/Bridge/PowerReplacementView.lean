import Bridge.PowerReplacementHistory

/-!
# Equality of old Selmer spaces from observable local data

A view consists exactly of the local characters at the visible sites.
Knowing only their inertia restrictions and assigned Frobenius labels
suffices to recover it. No equality at a masked or ineffective prime
is required.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 83000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (d : ℕ)
local notation "M" => p.val ^ (d+1)
local notation "C" => Multiplicative (ZMod (M))
local notation "k" => ZMod p

/-- The collection of already visible signed local characters. -/
abbrev View := ∀ v : Nat.Primes, Option (GLoc v →* (C))

def View.atPlace (D : View p d) (v : Nat.Primes) : Submodule (k) (classesAt E p v) :=
  match D v with
  | some γ => Higher.space E p d v (localDecoded p v d γ)
  | none => unramifiedAt E p v

def View.space (D : View p d) := withConditions E p (View.atPlace E p d D)

namespace Assignment
variable {E p d} (A : Assignment E p d) (odd : 3 ≤ p.val)
  (hi : (residual E p).IsIrreducible) (T : Set Nat.Primes)

def view : View p d :=
  fun v => if hv : v ∈ A.seen T then some (A.visible T v hv) else none

theorem read : View.space E p d (A.view T) = A.space T := by
  apply congrArg (withConditions E p)
  funext v
  unfold View.atPlace view condition
  split_ifs <;> rfl

variable (A' : Assignment E p d) (T' : Set Nat.Primes)

/-- Visible labels and inertia restrictions determine a common history
even when future active primes and future labels are different. -/
structure Match : Prop where
  sites : A.seen T = A'.seen T'
  inertia_eq : ∀ v ∈ A.seen T, ∀ g ∈ inertia v, A.seed (North.loc v g) = A'.seed (North.loc v g)
  labels : ∀ v (hv : v ∈ A.seen T) (hv' : v ∈ A'.seen T'),
    A.label ⟨v,A.seen_kept T hv⟩ = A'.label ⟨v,A'.seen_kept T' hv'⟩

theorem same_view (h : A.Match T A' T') : A.view T = A'.view T' := by
  funext v
  by_cases hv : v ∈ A.seen T
  · have hv' : v ∈ A'.seen T' := h.sites ▸ hv
    rw [view,view,dite_eq_left hv,dite_eq_left hv']
    apply congrArg some
    apply local_ext v (withLabel_lc _ _ _ A.lc) (withLabel_lc _ _ _ A'.lc)
    · intro g hg
      rw [withLabel_inertia _ _ _ _ hg,withLabel_inertia _ _ _ _ hg,h.inertia_eq _ hv g hg]
    · rw [withLabel_frob,withLabel_frob,h.labels v hv hv']
  · have hv' : v ∉ A'.seen T' := h.sites ▸ hv
    rw [view,view,dite_eq_right hv,dite_eq_right hv']

theorem same_space (h : A.Match T A' T') : A.space T = A'.space T' := by
  rw [← A.read T,A.same_view T A' T' h,A'.read T']

theorem view_empty_mask (v : Nat.Primes) (hv : v ∈ T) : A.view T v = none :=
  dite_eq_right (fun h => h.1 hv)

theorem view_inactive (v : Nat.Primes) (hv : ¬bad E p v) (hn : ¬A.hit v) :
    A.view T v = none :=
  dite_eq_right (fun h => h.2.elim hv hn)

end Assignment
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Assignment.same_view
#print axioms ECPoints.PowerLocal.Replacement.Assignment.same_space
