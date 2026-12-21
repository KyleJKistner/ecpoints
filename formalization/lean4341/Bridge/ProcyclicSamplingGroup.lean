import Bridge.ProcyclicSamplingSilent

/-!
# Counting SL₂ and its trace-two locus over the residue field

Split according to whether the upper-right entry vanishes. Both
coordinate charts are explicit and work also in characteristic two.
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
abbrev ScalarF := ZMod p
abbrev PlaneSL := Matrix.SpecialLinearGroup (Fin 2) (ZMod p)
abbrev Nonzero := {x : ZMod p // x ≠ 0}
local notation "F" => ScalarF p
local notation "M" => PlaneSL p
local notation "J" => Nonzero p

abbrev Chart := ((Nonzero p × ZMod p) ⊕ (ZMod p × Nonzero p × ZMod p))

def lower (a : J) (c : F) : M :=
  ⟨!![a.val,0;c,a.val⁻¹],by
    rw [det_fin_two]
    change a.val * a.val⁻¹ - 0*c = 1
    rw [mul_inv_cancel₀ a.property,zero_mul,sub_zero]⟩

def upper (a : F) (b : J) (d : F) : M :=
  ⟨!![a,b.val;(a*d-1)/b.val,d],by
    rw [det_fin_two]
    change a*d - b.val*((a*d-1)/b.val) = 1
    rw [mul_div_cancel₀ _ b.property,sub_sub_cancel]⟩

def fromChart : Chart p → M
  | .inl (a,c) => lower p a c
  | .inr (a,b,d) => upper p a b d

theorem first_nonzero (A : M) (h : A.val 0 1 = 0) : A.val 0 0 ≠ 0 := by
  have e := A.property
  rw [det_fin_two,h,zero_mul,sub_zero] at e
  exact left_ne_zero_of_mul_eq_one e

def toChart (A : M) : Chart p :=
  if h : A.val 0 1 = 0 then .inl (⟨A.val 0 0,first_nonzero p A h⟩,A.val 1 0)
  else .inr (A.val 0 0,⟨A.val 0 1,h⟩,A.val 1 1)

theorem chart_left (A : M) : fromChart p (toChart p A) = A := by
  have e := A.property
  rw [det_fin_two] at e
  unfold toChart
  split
  · rename_i h
    rw [h,zero_mul,sub_zero] at e
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact h.symm
    · rfl
    · exact inv_eq_of_mul_eq_one_right e
  · rename_i h
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · change (A.val 0 0 * A.val 1 1 - 1) / A.val 0 1 = A.val 1 0
      rw [div_eq_iff h,mul_comm (A.val 1 0)]
      linear_combination e
    · rfl

theorem chart_right (w : Chart p) : toChart p (fromChart p w) = w := by
  rcases w with ⟨a,c⟩ | ⟨a,b,d⟩
  · rw [toChart,dite_eq_left (show (fromChart p (.inl (a,c))).val 0 1 = 0 from rfl)]
    rfl
  · rw [toChart,dite_eq_right (show (fromChart p (.inr (a,b,d))).val 0 1 ≠ 0 from b.property)]
    rfl

def chart : M ≃ Chart p := ⟨toChart p,fromChart p,chart_left p,chart_right p⟩


theorem nonzero_card : Nat.card (Nonzero p) = p.val - 1 := by
  let _ : Unique {u : ZMod p // u = 0} :=
    ⟨⟨⟨0,rfl⟩⟩,fun u => Subtype.ext u.property⟩
  have he : Fintype.card {u : ZMod p // u = 0} = 1 := Fintype.card_unique
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun x : ZMod p => x = 0),
    ZMod.card,he]

theorem order : Nat.card (PlaneSL p) = p.val * (p.val^2 - 1) := by
  rw [Nat.card_congr (chart p),Chart,Nat.card_sum,Nat.card_prod,Nat.card_prod,
    Nat.card_prod,nonzero_card,Nat.card_zmod]
  obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero p.property.ne_zero
  rw [e,Nat.succ_sub_one,Nat.succ_eq_add_one,add_sq,Nat.one_pow,Nat.add_sub_cancel]
  ring

def tr (A : M) := A.val 0 0 + A.val 1 1

theorem tr_lower (a : J) (c : F) : tr p (lower p a c) = 2 ↔ a.val = 1 := by
  change a.val + a.val⁻¹ = 2 ↔ _
  constructor
  · intro h
    have hv := mul_inv_cancel₀ a.property
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination a.val*h - hv
  · intro h
    rw [h,inv_one,one_add_one_eq_two]

theorem tr_upper (a : F) (b : J) (d : F) : tr p (upper p a b d) = 2 ↔ d = 2-a := by
  change a+d = 2 ↔ _
  rw [add_comm,eq_sub_iff_add_eq]


def smallTrace : {x : J × F // tr p (lower p x.1 x.2) = 2} ≃ F where
  toFun x := x.val.2
  invFun c := ⟨(⟨1,one_ne_zero⟩,c),(tr_lower p _ _).mpr rfl⟩
  left_inv x := Subtype.ext (Prod.ext (Subtype.ext ((tr_lower p _ _).mp x.property).symm) rfl)
  right_inv _ := rfl

def bigTrace : {x : F × J × F // tr p (upper p x.1 x.2.1 x.2.2) = 2} ≃ F × J where
  toFun x := (x.val.1,x.val.2.1)
  invFun x := ⟨(x.1,x.2,2-x.1),(tr_upper p _ _ _).mpr rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl (Prod.ext rfl ((tr_upper p _ _ _).mp x.property).symm))
  right_inv _ := rfl

def traceChart : {A : M // tr p A = 2} ≃ F ⊕ (F × J) :=
  let e : {x : Chart p // tr p (fromChart p x) = 2} ≃ {A : M // tr p A = 2} :=
    (chart p).symm.subtypeEquiv (fun _ => Iff.rfl)
  e.symm.trans (Equiv.subtypeSum.trans (Equiv.sumCongr (smallTrace p) (bigTrace p)))

theorem trace_card : Nat.card {A : M // tr p A = 2} = p.val^2 := by
  rw [Nat.card_congr (traceChart p),Nat.card_sum,Nat.card_prod,nonzero_card,ScalarF,Nat.card_zmod]
  obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero p.property.ne_zero
  rw [e,Nat.succ_sub_one,Nat.succ_eq_add_one]
  ring

end Gamma

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.Gamma.chart_left
#print axioms ECPoints.Curve.Sampling.Gamma.chart_right
#print axioms ECPoints.Curve.Sampling.Gamma.order
#print axioms ECPoints.Curve.Sampling.Gamma.tr_lower
#print axioms ECPoints.Curve.Sampling.Gamma.tr_upper
#print axioms ECPoints.Curve.Sampling.Gamma.trace_card
