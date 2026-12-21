import Bridge.PowerReplacementSupport

/-!
# The product in the field support bound uses only past prime choices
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

namespace Positions
variable {m : ℕ}

def earlier (m i : ℕ) := Finset.univ.filter (fun j : Fin m => j.val < i)

theorem earlier_zero : earlier m 0 = ∅ := by
  ext j
  simp [earlier]

theorem earlier_step (i : Fin m) : earlier m (i.val+1) = insert i (earlier m i.val) := by
  ext j
  simp only [earlier,Finset.mem_filter,Finset.mem_insert,Finset.mem_univ,true_and,
    Nat.lt_succ_iff,Fin.ext_iff]
  omega

theorem absent (i : Fin m) : i ∉ earlier m i.val := by
  simp [earlier]

end Positions
open Positions

namespace Draw
variable (D : Draw E p d m)

theorem product_eq (n : ℕ) (hn : n ≤ m) :
    D.product n = D.product 0 * ∏ j ∈ earlier m n, (D.place j).val := by
  induction n with
  | zero => rw [earlier_zero,Finset.prod_empty,mul_one]
  | succ n ih =>
    let i : Fin m := ⟨n,hn⟩
    change D.product (i.val+1) = D.product 0 * ∏ j ∈ earlier m (i.val+1), (D.place j).val
    rw [D.next_product,earlier_step,Finset.prod_insert (absent i)]
    have e := ih (Nat.le_of_succ_le hn)
    change D.product i.val = _ at e
    rw [e,mul_left_comm]

end Draw

namespace Batch
variable (B : Batch E p d m)

theorem initial_product : B.draw.product 0 = B.base.product ∅ := by
  have eq := Assignment.match_of_table _ _ _ _ B.initial
  have view := B.draw.A.same_view _ _ _ eq
  unfold Draw.product Assignment.product
  rw [B.draw.A.outside_eq _ (A' := B.base) (T' := ∅) view]

end Batch

namespace Strip
variable {X : Fin m → Type} [∀ i, Fintype (X i)] (S : Strip E p d m X)

def prior (i : Fin m) (y : Row X) :=
  S.base.product ∅ * ∏ j ∈ earlier m i.val, (S.entry j (y j)).prime.val

theorem prior_eq (i : Fin m) (y : Row X) :
    (S.intervals.draw y).product i.val = S.prior i y := by
  change (S.batch y).draw.product i.val = _
  rw [(S.batch y).draw.product_eq i.val i.isLt.le,(S.batch y).initial_product]
  rfl

theorem prior_visible (i : Fin m) (y z : Row X)
    (h : ∀ j : Fin m, j.val < i.val → (S.entry j (y j)).prime = (S.entry j (z j)).prime) :
    S.prior i y = S.prior i z := by
  unfold prior
  congr 1
  exact Finset.prod_congr rfl fun j hj =>
    congrArg Subtype.val (h j (Finset.mem_filter.mp hj).2)

end Strip
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Strip.prior_eq
#print axioms ECPoints.PowerLocal.Replacement.Strip.prior_visible
