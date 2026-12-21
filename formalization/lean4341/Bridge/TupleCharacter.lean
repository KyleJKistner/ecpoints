import Bridge.LocalTupleKummer
import Bridge.KummerGood

/-!
# Explicit residual classes of a cyclic character

For odd p the linear tuple i ↦ −i·v has zero sum. Its twisted coboundary
is the diagonal of χ·v for each rational p-torsion vector v. If χ remains
nonzero on the kernel of the residual representation, evaluation at a
detecting element detects every such class. Away from p the exact index
then identifies the full local Kummer condition, also at bad reduction.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
namespace ECPoints.PadicChart
open Filter Topology

set_option synthInstance.maxHeartbeats 180000
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Selmer.SwitchRing.Frame Arithmetic KummerPreimage Primitive
open Selmer.ResidualRows Selmer.Bar Selmer.ContinuousFibre Selmer.FibreSubgroup
open ECPoints.Curve ECPoints.Local.Unramified
open scoped Fin.NatCast Fin.CommRing ECPoints.Tate

namespace Twist
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
  (χ : Additive (GLoc q) →+ Fin p.val) (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))
local notation "V" => Leaf p
local notation "k" => ZMod p
local notation "I" => Fin p.val
local notation "Z" => placeCycles (localRep E p q) (𝓝)

open Module
local notation "F" => Representation.invariants (localRep E p q)
local notation "π" => Submodule.mkQ (placeBoundaries (localRep E p q) (𝓝))

def coeff (g : GLoc q) : k := ZMod.finEquiv p.val (χ (.ofMul g))

lemma coeff_mul (g h : GLoc q) :
    coeff p q χ (g*h) = coeff p q χ g + coeff p q χ h := by
  unfold coeff
  rw [show χ (.ofMul (g*h)) = χ (.ofMul g)+χ (.ofMul h) from map_add χ _ _,map_add]

lemma coeff_pow (t : GLoc q) (n : ℕ) :
    coeff p q χ (t^n) = (n : k) * coeff p q χ t := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul]
    change ZMod.finEquiv _ (χ 0) = 0
    rw [map_zero,map_zero]
  | succ n ih =>
    rw [pow_succ,coeff_mul,ih,Nat.cast_succ,add_mul,one_mul]

lemma coeff_ne (g : GLoc q) (h : χ (.ofMul g) ≠ 0) : coeff p q χ g ≠ 0 :=
  (map_ne_zero_iff (ZMod.finEquiv p.val) (ZMod.finEquiv _).injective).mpr h

def kernel := (AddMonoidHom.toMultiplicativeRight χ).ker

lemma mem_kernel (g : GLoc q) : g ∈ kernel p q χ ↔ coeff p q χ g = 0 :=
  (map_eq_zero_iff (ZMod.finEquiv p.val) (ZMod.finEquiv _).injective).symm

def characterCycle (v : F) : Z :=
  ⟨fun g => coeff p q χ g • v.val, fun g => (lc g).mono fun h e =>
    congrArg (fun a => ZMod.finEquiv p.val a • v.val) e, by
    funext g h
    change localRep E p q g (coeff p q χ h • v.val) - coeff p q χ (g*h) • v.val +
      coeff p q χ g • v.val = 0
    rw [map_smul,v.property g,coeff_mul,add_smul]
    abel⟩

def characterMap : F →ₗ[k] classesAt E p q where
  toFun v := π (characterCycle E p q χ lc v)
  map_add' x y := by
    rw [← map_add]
    exact congrArg π (Subtype.ext (funext fun _ => smul_add _ _ _))
  map_smul' r v := by
    change π _ = r • π _
    rw [← map_smul]
    exact congrArg π (Subtype.ext (funext fun _ => smul_comm _ _ _))

lemma characterMap_apply (v : F) :
    characterMap E p q χ lc v = π (characterCycle E p q χ lc v) := rfl

lemma characterCycle_apply (v : F) (g : GLoc q) :
    (characterCycle E p q χ lc v).val g = coeff p q χ g • v.val := rfl

lemma index_sum_zero (hp : 3 ≤ p.val) : ∑ i : I, ZMod.finEquiv p.val i = 0 := by
  have h := Equiv.sum_comp (Equiv.neg I) (ZMod.finEquiv p.val)
  simp only [Equiv.neg_apply,map_neg,Finset.sum_neg_distrib] at h
  have e : 2 * ∑ i : I, ZMod.finEquiv p.val i = 0 := by
    rw [two_mul]
    exact (congrArg (fun x => x + _) h.symm).trans (neg_add_cancel _)
  exact (mul_eq_zero.mp e).resolve_left (Frames.two_ne hp)

lemma contains (hp : 3 ≤ p.val) :
    (characterMap E p q χ lc).range ≤ space E p q χ := by
  rintro _ ⟨v,rfl⟩
  rw [characterMap_apply,principal]
  let x (i : I) := localEmbed E p q (-(ZMod.finEquiv p.val i • v.val))
  have hx : ∑ i, x i = 0 := by
    unfold x
    rw [← map_sum,Finset.sum_neg_distrib,← Finset.sum_smul,index_sum_zero p hp,zero_smul,
      neg_zero,map_zero]
  refine ⟨⟨x,hx⟩,fun g i => ?_⟩
  change localAction E q g (localEmbed E p q _) - localEmbed E p q _ = _
  rw [← embed_action,← map_sub,characterCycle_apply]
  apply congrArg (localEmbed E p q)
  rw [map_neg,map_smul,v.property g,map_sub,sub_smul]
  unfold coeff
  abel

def Detected : Prop :=
  ∃ t, χ (.ofMul t) ≠ 0 ∧ ∀ v, localRep E p q t v = v

lemma character_injective (det : Detected E p q χ) :
    Function.Injective (characterMap E p q χ lc) := by
  obtain ⟨t,ht,he⟩ := det
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  rw [characterMap_apply] at hv
  obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hv
  have h : coeff p q χ t • v.val = localRep E p q t w - w := congrFun hw t
  rw [he,sub_self] at h
  exact Subtype.ext ((smul_eq_zero.mp h).resolve_left (coeff_ne p q χ t ht))

lemma explicit_space (hp : 3 ≤ p.val) (hne : q ≠ p) (det : Detected E p q χ) :
    space E p q χ = (characterMap E p q χ lc).range := by
  have := finite_at E p q
  symm
  apply Submodule.eq_of_le_of_finrank_le (contains E p q χ lc hp)
  rw [LinearMap.finrank_range_of_inj (character_injective E p q χ lc det),
    dimension E p q χ lc,ite_eq_right hne,add_zero]

lemma ratio_cycle (det : Detected E p q χ) (a : Z)
    (h : ∀ i ∈ kernel p q χ, a.val i = 0) :
    ∃ v : F, ∀ g, a.val g = coeff p q χ g • v.val := by
  obtain ⟨t,ht,hfix⟩ := det
  have nt := coeff_ne p q χ t ht
  have mul (g j : GLoc q) : a.val (g*j) = localRep E p q g (a.val j) + a.val g := by
    have e : localRep E p q g (a.val j) - a.val (g*j) + a.val g = 0 :=
      congrFun (congrFun a.property.2 g) j
    rw [sub_add_eq_add_sub,sub_eq_zero] at e
    exact e.symm
  have same (g j : GLoc q) (he : coeff p q χ g = coeff p q χ j) : a.val g = a.val j := by
    have h0 : coeff p q χ (g⁻¹*j) = 0 := by
      apply add_left_cancel (a := coeff p q χ g)
      rw [← coeff_mul,mul_inv_cancel_left,add_zero,he]
    have h1 := h _ ((mem_kernel p q χ _).mpr h0)
    have e := mul g (g⁻¹*j)
    rw [mul_inv_cancel_left,h1,map_zero,zero_add] at e
    exact e.symm
  have fix (g : GLoc q) : localRep E p q g (a.val t) = a.val t := by
    have e := same (g*t) (t*g) (by rw [coeff_mul,coeff_mul,add_comm])
    rw [mul,mul,hfix,add_comm (a.val g)] at e
    exact add_right_cancel e
  have pow (n : ℕ) : a.val (t^n) = (n : k) • a.val t := by
    induction n with
    | zero =>
      rw [pow_zero,Nat.cast_zero,zero_smul]
      exact h _ (kernel p q χ).one_mem
    | succ n ih =>
      rw [pow_succ',mul,hfix,ih,Nat.cast_succ,add_smul,one_smul]
  let v := (coeff p q χ t)⁻¹ • a.val t
  have hv : v ∈ F := fun g => by unfold v; rw [map_smul,fix]
  refine ⟨⟨v,hv⟩,fun g => ?_⟩
  let r := coeff p q χ g * (coeff p q χ t)⁻¹
  have e : coeff p q χ g = coeff p q χ (t^r.val) := by
    rw [coeff_pow,ZMod.natCast_zmod_val]
    exact (inv_mul_cancel_right₀ nt _).symm
  rw [same g _ e,pow,ZMod.natCast_zmod_val]
  exact mul_smul _ _ _

lemma character_eq_kernel (det : Detected E p q χ) :
    (characterMap E p q χ lc).range =
      Local.Unramified.classes (localRep E p q) (kernel p q χ) := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    refine (mem_classes _).mpr ⟨characterCycle E p q χ lc v,?_,rfl⟩
    intro i hi
    rw [characterCycle_apply,(mem_kernel p q χ i).mp hi,zero_smul]
  · intro x hx
    obtain ⟨a,h,rfl⟩ := (mem_classes _).mp hx
    obtain ⟨v,hv⟩ := ratio_cycle E p q χ det a h
    exact ⟨v,congrArg π (Subtype.ext (funext fun g => (hv g).symm))⟩

include lc in
theorem restriction_kernel (hp : 3 ≤ p.val) (hne : q ≠ p) (det : Detected E p q χ) :
    space E p q χ =
      LinearMap.ker (AllPlaces.onSubgroup (localRep E p q) (𝓝) (kernel p q χ) ∘ₗ
        (archiveEquiv (localRep E p q)).toLinearMap) := by
  rw [explicit_space E p q χ lc hp hne det,character_eq_kernel E p q χ lc det,
    classes_eq_ker _ (local_constant E p q)]


theorem trivial_space : space E p q 0 = kummerSpace E p q := by
  have := finite_at E p q
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx
    obtain ⟨a,rfl⟩ := (placeBoundaries (localRep E p q) (𝓝)).mkQ_surjective x
    obtain ⟨z,hz⟩ := (principal E p q 0 a).mp hx
    apply (kummer_principal E p q a).mpr
    refine ⟨z.val 0,funext fun g => ?_⟩
    have h := hz g 0
    rw [AddMonoidHom.zero_apply,sub_zero] at h
    exact h
  · rw [kummer_rank,dimension E p q 0 (fun _ => Filter.Eventually.of_forall fun _ => rfl)]

def Ramifies : Prop := ∃ t ∈ inertia q, χ (.ofMul t) ≠ 0

lemma detects_inertia (hne : q ≠ p) (good : Ramification.Good E q)
    (t : GLoc q) (ht : t ∈ inertia q) (v : V) : localRep E p q t v = v := by
  apply Curve.embed_injective E p q
  rw [embed_action]
  exact local_power_inertia E p q hne good 1 _
    (by rw [pow_one,embed_killed]) _ ht

lemma detected_good (hne : q ≠ p) (good : Ramification.Good E q)
    (ram : Ramifies p q χ) : Detected E p q χ := by
  obtain ⟨t,ht,h⟩ := ram
  exact ⟨t,h,detects_inertia E p q hne good t ht⟩

include lc in
theorem good_unramified (hne : q ≠ p) (good : Ramification.Good E q)
    (unr : ¬ Ramifies p q χ) : space E p q χ = unramifiedAt E p q := by
  have := finite_at E p q
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx
    obtain ⟨a,rfl⟩ := (placeBoundaries (localRep E p q) (𝓝)).mkQ_surjective x
    obtain ⟨z,hz⟩ := (principal E p q χ a).mp hx
    refine (mem_unramifiedAt E p q _).mpr ⟨a,?_,rfl⟩
    intro i hi
    have h := hz i 0
    rw [show χ (.ofMul i) = 0 from by_contra fun hn => unr ⟨i,hi,hn⟩,sub_zero] at h
    have h0 : localAction E q i (p.val^1 • z.val 0) = p.val^1 • z.val 0 := by
      rw [map_nsmul,← sub_eq_zero,← smul_sub,h,pow_one,embed_killed]
    apply Curve.embed_injective E p q
    rw [map_zero,← h,local_inertial_division E q good _ (residue_characteristic p hne 1)
      i hi _ h0,sub_self]
  · rw [unramified_fixed,dimension E p q χ lc,ite_eq_right hne,add_zero]

theorem good_ramified (hp : 3 ≤ p.val) (hne : q ≠ p) (good : Ramification.Good E q)
    (ram : Ramifies p q χ) : space E p q χ = (characterMap E p q χ lc).range :=
  explicit_space E p q χ lc hp hne (detected_good E p q χ hne good ram)

include lc in
theorem complementary (hp : 3 ≤ p.val) (hne : q ≠ p) (good : Ramification.Good E q)
    (ram : Ramifies p q χ) : IsCompl (space E p q χ) (unramifiedAt E p q) := by
  have := finite_at E p q
  have dis : Disjoint (space E p q χ) (unramifiedAt E p q) := by
    rw [good_ramified E p q χ lc hp hne good ram,← kummer_eq_unramified E p q hne good]
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨v,rfl⟩ hv
    obtain ⟨t,ht,hn⟩ := ram
    have e := (kummer_iff_inertia E p q hne good _).mp hv t ht
    change coeff p q χ t • v.val = 0 at e
    have hz : v = 0 := Subtype.ext ((smul_eq_zero.mp e).resolve_left (coeff_ne p q χ t hn))
    rw [hz,map_zero]
  refine ⟨dis,codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq (space E p q χ) (unramifiedAt E p q)
  rw [disjoint_iff.mp dis,finrank_bot,add_zero] at h
  rw [h,half E p q χ lc hp,two_mul,unramified_fixed,dimension E p q χ lc,ite_eq_right hne,add_zero]

end Twist
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.explicit_space
#print axioms ECPoints.PadicChart.Twist.restriction_kernel
#print axioms ECPoints.PadicChart.Twist.trivial_space
#print axioms ECPoints.PadicChart.Twist.good_unramified
#print axioms ECPoints.PadicChart.Twist.good_ramified
#print axioms ECPoints.PadicChart.Twist.complementary
