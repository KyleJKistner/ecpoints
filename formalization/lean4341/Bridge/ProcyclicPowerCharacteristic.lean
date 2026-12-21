import Bridge.ProcyclicPowerFaithful

/-!
# Characteristic zero for endomorphisms of the primitive twist
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 7300

namespace ECPoints.Global.RelativeVariety.Model
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve CategoryTheory
open scoped Fin.CommRing Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {k : ℕ}
  {α : Additive GQ →+ Fin (p.val ^ (k+1))} (D : Model E p k α)
local notation "F" => Fin (p.val ^ (k+1))
local notation "Z" => ZMod (p.val ^ (k+1))
local notation "P" => SAV.AbVar.Point (variety E) (AlgebraicClosure ℚ)
local notation "A" => SAV.AbVar.Point (Model.variety D) (AlgebraicClosure ℚ)

local notation "M" => D.image
local notation "S" => CategoryTheory.End (ImageModel.B (Model.image D))
local notation "N" => p.val ^ (k+1)

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.NumberTheory.RankCircuits.XL.Reef

theorem geometric_witness (n : ℕ) (hn : n ≠ 0) : ∃ x : A, n • x ≠ 0 := by
  obtain ⟨u,hu,_⟩ := Residues.exists_ne_neg E
  obtain ⟨y,hy⟩ := (Reef.geometry.fibrous (spread E QB)).divide hn u
  let f : (F) → Tate.Geom E := Pi.single 0 y
  have hs : ((p.val ^ k : ℕ) : F) ≠ 0 := by
    rw [Ne,Fin.natCast_eq_zero]
    exact Nat.not_dvd_of_pos_of_lt (pow_pos p.property.pos k) (by
      rw [pow_succ]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left p.property.one_lt (pow_pos p.property.pos k))
  have h := step_mem (pow_succ p.val k) f
  obtain ⟨x,hx⟩ := D.globalPoints.surjective ⟨_,h⟩
  refine ⟨x,fun e => ?_⟩
  have e' := congrArg D.globalPoints e
  rw [map_nsmul,hx,map_zero] at e'
  have ecoe := congrFun (congrArg Subtype.val e') 0
  change n • (f (0 + (p.val ^ k : ℕ)) - f 0) = 0 at ecoe
  unfold f at ecoe
  rw [zero_add,Pi.single_eq_of_ne hs,Pi.single_eq_same,zero_sub,smul_neg,hy] at ecoe
  exact (neg_ne_zero.mpr hu) ecoe


theorem end_charZero : CharZero (S) := by
  apply charZero_of_inj_zero
  intro n he
  by_contra hn
  obtain ⟨x,hx⟩ := D.geometric_witness n hn
  apply hx
  apply ((M).sections QB).injective
  refine (map_nsmul ((M).sections QB) n x).trans (Eq.trans ?_ (map_zero _).symm)
  let y := (M).sections QB x
  have e : n • 𝟙 (M).B = 0 := (show n • (1 : S) = ↑n from nsmul_one n).trans he
  have h := Sec.map_nsmulHom n (𝟙 (M).B) y
  have h₀ := Sec.map_nsmulHom 0 (𝟙 (M).B) y
  rw [zero_smul,zero_smul] at h₀
  rw [e,Sec.map_id,h₀] at h
  exact h.symm

end ECPoints.Global.RelativeVariety.Model

#print axioms ECPoints.Global.RelativeVariety.Model.geometric_witness
#print axioms ECPoints.Global.RelativeVariety.Model.end_charZero
