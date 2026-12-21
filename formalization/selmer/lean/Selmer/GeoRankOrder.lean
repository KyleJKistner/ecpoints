import Selmer.GeoRank
import Selmer.GeoBaseline
import Selmer.CycloRamification

/-!
# Ramification on the actual geometric points

The cyclotomic relation holds in the order before completion. This
produces a unit in the order itself, so the rational point index
calculation does not require an action of the completed ring on points.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Cyclo.Data
open KummerPreimage

variable {J k : Type} [CommRing J] [StarRing J] [Field k] {p : ℕ}
  (C : Data J k p) (hp : Irreducible p)

theorem order_regular : Function.Injective (fun x : C.order => C.uniformInOrder * x) := by
  intro x y h
  exact C.order.subtype_injective (C.uniformizer.regular (congrArg Subtype.val h))

section Expansion

variable {a : ℕ} (D : Data J k (a+1)) (hp' : Irreducible (a+1))

include hp' in
theorem order_divides : (↑(a+1) : D.order) ∣ D.uniformInOrder ^ a := by
  let z := D.uniformInOrder
  have root : (z+1) ^ (a+1) = 1 := by
    rw [show z+1 = D.rootInOrder from sub_add_cancel _ _]
    apply D.order.subtype_injective
    rw [map_pow,map_one]
    exact D.root
  rw [add_pow,Finset.sum_range_succ,Finset.sum_range_succ'] at root
  simp only [one_pow,mul_one,Nat.choose_self,Nat.cast_one,pow_zero,Nat.choose_zero_right,
    Nat.zero_add] at root
  let t := ∑ i ∈ Finset.range a, z ^ i * (((a+1).choose (i+1) : ℕ) : D.order)
  have e : (∑ i ∈ Finset.range a, z ^ (i+1) * (((a+1).choose (i+1) : ℕ) : D.order)) =
      z * t := by
    unfold t
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ',mul_assoc]
  rw [e,pow_succ'] at root
  have hz : z ^ a = -t := by
    apply D.order_regular
    change z * z ^ a = z * -t
    rw [mul_neg]
    calc
      _ = z * t + 1 + z * z ^ a - 1 - z * t := by abel
      _ = _ := by rw [root,sub_self,zero_sub]
  change _ ∣ z ^ a
  rw [hz,dvd_neg]
  apply Finset.dvd_sum
  intro i hi
  apply dvd_mul_of_dvd_right
  obtain ⟨b,hb⟩ := D.choose_dvd hp' (i := i+1) (Nat.succ_pos i)
    (Nat.succ_lt_succ (Finset.mem_range.mp hi))
  exact ⟨b,by rw [hb,Nat.cast_mul]⟩

end Expansion

variable [Finite k] (size : Nat.card k = p)

include hp size in
theorem order_unit :
    ∃ u : C.orderˣ, C.uniformInOrder ^ (p-1) = (p : C.order) * (u : C.order) := by
  have d : C.uniformInOrder ^ (p-1) ∣ (p : C.order) := by
    apply (C.integralOrder hp size).reflect
    change C.π ^ (p-1) ∣ C.order.subtype (p : C.order)
    rw [map_natCast]
    exact (C.ramification hp).dvd
  have d' : (p : C.order) ∣ C.uniformInOrder ^ (p-1) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    exact C.order_divides hp
  obtain ⟨w,hw⟩ := d
  obtain ⟨v,hv⟩ := d'
  have both : w * v = 1 := by
    apply KummerControl.power_injective (π := C.uniformInOrder) (T := C.order) C.order_regular (p-1)
    change C.uniformInOrder ^ (p-1) * (w*v) = C.uniformInOrder ^ (p-1) * 1
    rw [← mul_assoc,← hw,mul_one,← hv]
  exact ⟨⟨v,w,(mul_comm v w).trans both,both⟩,hv⟩

variable {A : Type} {G T : Type*} [Group G] [AddCommGroup A] [Module C.order A]
  [AddCommGroup T] [Module J T] {L : G →* Module.End J T}
  {N : G → Filter G} {M : G →* AddMonoid.End A}
  (W : Tower C.π L N M) (scalar : ∀ a, W.φ a = C.uniformInOrder • a)

omit [Finite k] in
include scalar in
theorem order_isogeny (n : ℕ) (a : A) : (W.φ ^ n) a = C.uniformInOrder ^ n • a := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_smul]
    exact (scalar _).trans (congrArg (C.uniformInOrder • ·) ih)

include scalar hp size in
theorem rational_ramified : W.Ramified p := by
  have lin (g : G) (s : C.order) (x : A) : M g (s • x) = s • M g x := by
    refine C.commute_order (M g) ?_ s x
    intro y
    have e : C.rootInOrder = C.uniformInOrder + 1 := (sub_add_cancel _ _).symm
    rw [e,add_smul,add_smul,one_smul,one_smul,map_add,← scalar,← scalar,W.commute]
  obtain ⟨u,hu⟩ := C.order_unit hp size
  let act (s : C.order) (x : rational M) : rational M :=
    ⟨s • x.val,fun g => by rw [lin,x.property g]⟩
  let v : rational M ≃+ rational M := {
    toFun := act u
    invFun := act ↑u⁻¹
    left_inv := fun x => Subtype.ext (show (↑u⁻¹ : C.order) • (u : C.order) • x.val = x.val by
      rw [← mul_smul,Units.inv_mul,one_smul])
    right_inv := fun x => Subtype.ext (show (u : C.order) • (↑u⁻¹ : C.order) • x.val = x.val by
      rw [← mul_smul,Units.mul_inv,one_smul])
    map_add' _ _ := Subtype.ext (smul_add _ _ _) }
  refine ⟨v,fun x => Subtype.ext ?_⟩
  change (W.φ ^ (p-1)) x.val = p • ((u : C.order) • x.val)
  rw [C.order_isogeny W scalar,hu,mul_smul,Nat.cast_smul_eq_nsmul]

end Selmer.Cyclo.Data

#print axioms Selmer.Cyclo.Data.order_divides
#print axioms Selmer.Cyclo.Data.order_unit
#print axioms Selmer.Cyclo.Data.rational_ramified
