import Bridge.PowerReplacementGenerators

/-!
# Uniform fibres of projected generators

The extra factor in a lifted mark is the whole kernel of the
restriction. This includes the extra generator
multiplicity when the full order is greater than the projected order.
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
variable {G : Type} [CommGroup G] [Fintype G]
  {ℓ : G →* Sampling.Cyclic p (d+1)} {C : Subgroup G} {h n : ℕ}

namespace InertiaType
variable (H : InertiaType ℓ C h n)

omit [Fintype G] in
def representative (H : InertiaType ℓ C h n) (t : Choice.Direction p d n) : C :=
  (H.onto_direction t).choose

omit [Fintype G] in
theorem representative_map (t : Choice.Direction p d n) :
    ℓ (H.representative t).val = t.val :=
  (H.onto_direction t).choose_spec

omit [Fintype G] in
def remainder (H : InertiaType ℓ C h n) (x : Generator C) : Residue ℓ C :=
  ⟨(⟨x.val,x.mem⟩ : C) / H.representative (H.project x),by
    change ℓ (x.val / (H.representative (H.project x)).val) = 1
    rw [map_div,H.representative_map]
    exact div_self' _⟩

omit [Fintype G] in
theorem kernel_val (k : Residue ℓ C) : ℓ k.val.val = 1 := k.property

def lift (H : InertiaType ℓ C h n) (t : Choice.Direction p d n) (k : Residue ℓ C) :
    Generator C :=
  ⟨k.val.val * (H.representative t).val,H.generates
    (C.mul_mem k.val.property (H.representative t).property) (by
      rw [map_mul,kernel_val,H.representative_map,one_mul,t.property])⟩

theorem project_lift (t : Choice.Direction p d n) (k : Residue ℓ C) :
    H.project (H.lift t k) = t := by
  apply Subtype.ext
  change ℓ (k.val.val * (H.representative t).val) = t.val
  rw [map_mul,kernel_val,H.representative_map,one_mul]

def split (H : InertiaType ℓ C h n) :
    Generator C ≃ Choice.Direction p d n × Residue ℓ C where
  toFun x := (H.project x,H.remainder x)
  invFun u := H.lift u.1 u.2
  left_inv x := by
    apply Subtype.ext
    exact div_mul_cancel x.val (H.representative (H.project x)).val
  right_inv u := by
    apply Prod.ext (H.project_lift _ _)
    apply Subtype.ext
    change (⟨(H.lift u.1 u.2).val,(H.lift u.1 u.2).mem⟩ : C) /
      H.representative (H.project (H.lift u.1 u.2)) = u.2.val
    rw [H.project_lift]
    exact mul_div_cancel_right u.2.val (H.representative u.1)

theorem split_val (x : Generator C) : (H.split x).1.val = ℓ x.val := rfl

include H in
theorem count (le : n ≤ d) :
    Fintype.card (Generator C) = p.val^n * (p.val-1) * p.val^(h-n) := by
  rw [Fintype.card_congr H.split,Fintype.card_prod,Choice.direction_card p d n le,H.kernel_size]

end InertiaType

namespace Orientation

omit [Fintype G] in
theorem factor_map (D : Orientation) (q : Nat.Primes) (g : G) (hg : orderOf g ∣ q.val-1)
    (ht : orderOf (ℓ g) ∣ q.val-1) :
    ℓ.comp (D.factor q g hg) = D.factor q (ℓ g) ht := by
  have e := D.direct_eq q (ℓ g) ht (ℓ.comp (D.direct q g hg))
    (by rw [MonoidHom.comp_apply,D.direct_apply])
  rw [factor,factor,e]
  rfl

end Orientation
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.InertiaType.split
#print axioms ECPoints.PowerLocal.Replacement.InertiaType.count
#print axioms ECPoints.PowerLocal.Replacement.Orientation.factor_map
