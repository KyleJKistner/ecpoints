import Bridge.PowerReplacementAssemble
import Bridge.PowerReplacementTrial

/-!
# A stratum of disjoint effective marking intervals

The effective label may be included in each interval mark or fixed
in advance by position. All unselected factors and labels are in the
base assignment. No local table or coherence hypotheses are needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6400
set_option synthInstance.maxHeartbeats 120000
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
variable (m : ℕ)

open Positions

variable {E p d} in
def Entry.table (a : Entry E p d) : Table p d :=
  fun v => if v = a.prime then
    some ⟨(a.factor.comp (North.loc v)).comp (inertia v).subtype,a.label⟩
  else none

namespace Batch
variable {E p d m} (B : Batch E p d m)

theorem slot (i : Fin m) : B.draw.slot i = (B.item i).table := by
  funext v
  by_cases he : v = (B.item i).prime
  · subst v
    have eq : (B.item i).prime = B.draw.place i := rfl
    rw [Draw.slot,Entry.table,dite_eq_left eq,ite_eq_left rfl]
    apply congrArg some
    apply Prod.ext
    · exact MonoidHom.ext fun g => B.inertia_at i g.val g.property
    · exact B.label_at i _
  · have h : v ≠ B.draw.place i := he
    rw [Draw.slot,Entry.table,dite_eq_right h,ite_eq_right he]

end Batch

/-- Coordinate marks may be sampled with arbitrary nonnegative weights. -/
structure Strip (X : Fin m → Type) [∀ i, Fintype (X i)] where
  base : Assignment E p d
  entry : ∀ i, X i → Entry E p d
  separate : ∀ i j, i ≠ j → ∀ a b, (entry i a).prime ≠ (entry j b).prime
  fresh : ∀ i a, (entry i a).prime ∉ base.kept
  w : ∀ i, X i → ℚ
  nonneg : ∀ i a, 0 ≤ w i a
  pos : ∀ i, 0 < ∑ a, w i a

namespace Strip
variable {E p d m} {X : Fin m → Type} [∀ i, Fintype (X i)] (S : Strip E p d m X)

def batch (y : Row X) : Batch E p d m where
  base := S.base
  item i := S.entry i (y i)
  separate := fun {i j} eq => by_contra fun ne => S.separate i j ne (y i) (y j) eq
  fresh i := S.fresh i (y i)

def intervals : Intervals E p d m X where
  draw y := (S.batch y).draw
  prime i a := (S.entry i a).prime
  location _ _ := rfl
  base y z := (S.batch y).initial.trans (S.batch z).initial.symm
  entry y z i h := by
    rw [(S.batch y).slot,(S.batch z).slot]
    exact congrArg (fun a => (S.entry i a).table) h
  w := S.w
  nonneg := S.nonneg
  pos := S.pos

theorem total (y : Row X) :
    (S.intervals.draw y).A.hits.card = m + S.base.hits.card := (S.batch y).total

def block (S : Strip E p d m X) (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (budget : (2:ℚ) ^ (c₃ E p + 2*S.base.hits.card) ≤ 3^m) : WideBlock E p d :=
  S.intervals.block odd hi (t := m + S.base.hits.card) (fun y => (S.total y).le)
    (by simpa only [allowance,Nat.add_sub_cancel_left] using budget)

theorem upper (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    {u δ : ℚ} (window : Window u δ (c₃ E p) (m + S.base.hits.card) m)
    (small : 1580*δ ≤ 337*u) (n : ℕ) :
    Selmer.Support.mass (weight S.w)
        (fun y => n ≤ finrank (k) ((S.batch y).assignment.space ∅)) ≤
      Selmer.Support.mass (weight S.w) S.intervals.failed +
      (13/2) * (∑ y, weight S.w y) / 2^n :=
  S.intervals.upper odd hi (fun y => (S.total y).le) window small n

end Strip
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Batch.slot
#print axioms ECPoints.PowerLocal.Replacement.Strip.block
#print axioms ECPoints.PowerLocal.Replacement.Strip.upper
