import Bridge.ProcyclicSamplingGroup
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Widths of two-dimensional determinant-one matrices

A trace-two matrix is either the identity (width two) or a
nonidentity unipotent (width one). Every other matrix has width zero.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical


open Matrix
open scoped Matrix
namespace Gamma
variable (p : Nat.Primes)
local notation "F" => ScalarF p
local notation "M" => PlaneSL p

def dim (A : M) : ℕ := width p (Matrix.toLin' A.val)

theorem leaf_dim : Module.finrank (ZMod p) (Leaf p) = 2 := by
  change Module.finrank (ZMod p) (Fin 2 → ZMod p) = _
  simp

theorem dim_bound (A : M) : dim p A ≤ 2 :=
  (Submodule.finrank_le _).trans_eq (leaf_dim p)

theorem dim_eq_two (A : M) : dim p A = 2 ↔ A = 1 := by
  conv_lhs => rhs; rw [← leaf_dim p]
  rw [dim,width,← Submodule.eq_top_iff_finrank_eq,LinearMap.ker_eq_top,
    sub_eq_zero]
  have h : Matrix.toLin' (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 := Matrix.toLin'_one
  constructor
  · intro e
    exact Subtype.ext (Matrix.toLin'.injective (e.trans h.symm))
  · intro e
    rw [e]
    exact h

theorem det_iff (A : M) : (A.val - 1).det = 0 ↔ tr p A = 2 := by
  have e := A.property
  rw [det_fin_two] at e
  simp only [det_fin_two,Matrix.sub_apply,Matrix.one_apply,ite_true,zero_ne_one,ite_false,
    one_ne_zero,sub_zero,tr]
  constructor
  · intro h
    linear_combination e - h
  · intro h
    linear_combination e - h

theorem dim_eq_zero (A : M) : dim p A = 0 ↔ tr p A ≠ 2 := by
  rw [dim,width,Submodule.finrank_eq_zero,LinearMap.ker_eq_bot',ne_eq,← det_iff,
    ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [LinearMap.sub_apply,Module.End.one_apply,Matrix.toLin'_apply,Matrix.sub_mulVec,
    Matrix.one_mulVec]
  exact ⟨fun h ⟨v,e,hv⟩ => e (h v hv),fun h v e => by_contra fun hv => h ⟨v,hv,e⟩⟩

theorem dim_eq_one (A : M) : dim p A = 1 ↔ tr p A = 2 ∧ A ≠ 1 := by
  have he : tr p A = 2 ↔ dim p A ≠ 0 := by
    simpa only [ne_eq,not_not] using not_congr (dim_eq_zero p A).symm
  have he' : A ≠ 1 ↔ dim p A ≠ 2 := not_congr (dim_eq_two p A).symm
  rw [he,he']
  have h := dim_bound p A
  omega


theorem card_not {X : Type*} [Finite X] (P : X → Prop) :
    Nat.card {x : X // ¬P x} = Nat.card X - Nat.card {x : X // P x} := by
  let _ := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl]

theorem card_zero :
    Nat.card {A : M // dim p A = 0} = p.val * (p.val^2-1) - p.val^2 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (dim_eq_zero p)),
    card_not (fun A : M => tr p A = 2),trace_card,order]

theorem card_two : Nat.card {A : M // dim p A = 2} = 1 := by
  let _ : Unique {u : M // u = 1} := ⟨⟨⟨1,rfl⟩⟩,fun u => Subtype.ext u.property⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight (dim_eq_two p)),Nat.card_unique]

theorem card_one : Nat.card {A : M // dim p A = 1} = p.val^2 - 1 := by
  let i : {A : M // tr p A = 2} := ⟨1,by
    rw [tr,Matrix.SpecialLinearGroup.coe_one,Matrix.one_apply_eq,Matrix.one_apply_eq,
      one_add_one_eq_two]⟩
  let e := (Equiv.subtypeEquivRight (dim_eq_one p)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun A : M => tr p A = 2)
      (fun A => A ≠ 1)).symm
  let f : {A : {A : M // tr p A = 2} // A.val ≠ 1} ≃ {A // A ≠ i} :=
    Equiv.subtypeEquivRight fun x => by
      change x.val ≠ i.val ↔ x ≠ i
      exact not_congr (Subtype.ext_iff (a1 := x) (a2 := i)).symm
  let _ : Unique {u // u = i} := ⟨⟨⟨i,rfl⟩⟩,fun u => Subtype.ext u.property⟩
  have h₁ : Nat.card {u // u = i} = 1 := Nat.card_unique
  rw [Nat.card_congr (e.trans f),card_not (fun A => A = i),trace_card,h₁]

theorem card_zero_pos : 0 < Nat.card {A : M // dim p A = 0} := by
  rw [card_zero]
  apply Nat.sub_pos_of_lt
  have h : p.val + 1 < p.val ^ 2 := by nlinarith [p.property.two_le]
  have ht := Nat.mul_lt_mul_of_pos_left (show p.val < p.val ^ 2 - 1 by omega) p.property.pos
  exact (pow_two p.val) ▸ ht

end Gamma

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.Gamma.dim_bound
#print axioms ECPoints.Curve.Sampling.Gamma.dim_eq_zero
#print axioms ECPoints.Curve.Sampling.Gamma.dim_eq_one
#print axioms ECPoints.Curve.Sampling.Gamma.dim_eq_two
#print axioms ECPoints.Curve.Sampling.Gamma.card_zero
#print axioms ECPoints.Curve.Sampling.Gamma.card_one
#print axioms ECPoints.Curve.Sampling.Gamma.card_two
#print axioms ECPoints.Curve.Sampling.Gamma.card_zero_pos
