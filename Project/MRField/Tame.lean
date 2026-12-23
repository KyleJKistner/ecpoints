import MRField.Choices
import OAI.NumberTheory.Transcendence.Arith.Local.Adic
import OAI.NumberTheory.Transcendence.Arith.Place.Residue

/-!
# The tame places

Hensel lifting identifies the n-th roots of unity in the residue and
local fields. It also puts every principal unit in the n-th powers.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Tame
open Local IsLocalRing Polynomial
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)

theorem unit (ht : ¬ v.resPrime.val ∣ n) :
    IsUnit (n : integers v.place.Completion) := by
  have h := mt ((v.red_eq_zero n).trans (v.natCast_mem n)).mp ht
  rw [map_natCast] at h
  rw [← notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_natCast]
  exact h

theorem principal (ht : ¬ v.resPrime.val ∣ n)
    (x : v.place.Completionˣ) (hx : x ∈ v.place.subgroup) (hc : ‖x.val - 1‖ < 1) :
    ∃ y : v.place.Completionˣ, y ^ n = x := by
  let R := integers v.place.Completion
  have hn : n ≠ 0 := fun e => ht (e.symm ▸ dvd_zero _)
  let a : R := ⟨x.val, (Place.mem_subgroup_fin v x).mp hx |>.le⟩
  have ha : residue R a = 1 := (residue_eq_iff_norm.mpr hc).trans (map_one (residue R))
  obtain ⟨y,hy,_⟩ := exists_simple_lift (R := R) (monic_X_pow_sub_C a hn) 1
    (by simpa using sub_eq_zero.mpr ha.symm)
    (by simpa [derivative_X_pow] using ((unit v ht).map (residue R)).ne_zero)
  have he : y ^ n = a := by simpa [sub_eq_zero] using hy
  have eq : (y.val : v.place.Completion) ^ n = x.val := congrArg Subtype.val he
  have hne : (y.val : v.place.Completion) ≠ 0 := by
    intro h
    exact x.ne_zero (eq.symm.trans (by rw [h,zero_pow hn]))
  exact ⟨Units.mk0 _ hne, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact eq)⟩

theorem depth (ht : ¬ v.resPrime.val ∣ n) (ψ : Hecke K) (h : ψ ^ n = 1) :
    Cond.depth ψ v ≤ 1 := by
  rw [Cond.spec]
  intro x hx hc
  obtain ⟨y,rfl⟩ := principal v ht x hx (by simpa [Cond.close] using hc)
  rw [map_pow,← Char.pow_apply,← Hecke.component_pow,h]
  rfl

theorem primitive_res (hd : n ∣ v.asIdeal.absNorm - 1) :
    ∃ z : res v.place.Completion, IsPrimitiveRoot z n := by
  let F := res v.place.Completion
  have : Finite F := Nat.finite_of_card_ne_zero (v.card_res ▸ (Cond.qpos v).ne')
  have he : Nat.card Fˣ = v.asIdeal.absNorm - 1 := by rw [Nat.card_units,v.card_res]
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hpr : IsPrimitiveRoot (g.val : F) (Nat.card Fˣ) :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_units.trans hg)
  obtain ⟨b,hb⟩ := (show n ∣ Nat.card Fˣ by rwa [he])
  have hbn : b ≠ 0 := by
    intro e
    exact (Nat.card_pos (α := Fˣ)).ne' (by rw [hb,e,mul_zero])
  have h := hpr.pow_of_dvd hbn (dvd_of_mul_left_eq n hb.symm)
  rw [hb,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hbn)] at h
  exact ⟨_,h⟩

theorem enough (hn : n ≠ 0) (ht : ¬ v.resPrime.val ∣ n) (hd : n ∣ v.asIdeal.absNorm - 1) :
    Ray.choices n v.place = n := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨z,hz⟩ := primitive_res v hd
  obtain ⟨y,hy,ey⟩ := exists_root_of_unity_lift (unit v ht) z hz.pow_eq_one
  have h : IsPrimitiveRoot y n := by
    refine ⟨hy,fun d he => hz.dvd_of_pow_eq_one d ?_⟩
    rw [← ey,← map_pow,he,map_one]
  rw [Ray.count_choices v hn ht]
  exact (h.map_of_injective (f := (integers v.place.Completion).subtype)
    Subtype.val_injective).card_rootsOfUnity

end Tame
end MRField
#print axioms MRField.Tame.depth
#print axioms MRField.Tame.enough
