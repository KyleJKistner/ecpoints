import Selmer.GeoOrder

/-!
# Action of the completed ring on a primary subgroup

For a local order O the completed scalars act on every stable additive
subgroup of the geometric module killed elementwise by powers of the
uniformizer. At a point killed at level n, any representative modulo
that level gives the same action. No choice of lattice is involved.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6000

namespace ECPoints.Global.NorthBridge.PrimaryOrder
open Selmer.KummerPreimage

variable {R S A : Type*} [CommRing R] [CommRing S] [AddCommGroup A] [Module S A]
  {π : R} (O : LocalOrder π S) (H : AddSubgroup A)
  (stable : ∀ (r : S) (x : H), r • x.val ∈ H)
  (tors : ∀ x : H, ∃ n : ℕ, O.σ ^ n • x.val = 0)

theorem higher {n m : ℕ} (h : n ≤ m) {x : A} (hx : O.σ ^ n • x = 0) :
    O.σ ^ m • x = 0 := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  rw [hd,add_comm,pow_add,mul_smul,hx,smul_zero]

theorem by_level (n m : ℕ) (r : R) (x : A)
    (hn : O.σ ^ n • x = 0) (hm : O.σ ^ m • x = 0) :
    O.approx n r • x = O.approx m r • x := by
  rcases le_total n m with h|h
  · exact O.act_eq n r _ (dvd_trans (pow_dvd_pow π h) (O.approx_spec m r)) x hn
  · exact (O.act_eq m r _ (dvd_trans (pow_dvd_pow π h) (O.approx_spec n r)) x hm).symm

noncomputable def scale (r : R) (x : H) : H :=
  ⟨O.approx (tors x).choose r • x.val,stable _ _⟩

theorem scale_at (r : R) (x : H) (n : ℕ) (hx : O.σ ^ n • x.val = 0) :
    (scale O H stable tors r x).val = O.approx n r • x.val :=
  by_level O _ n r x.val (tors x).choose_spec hx


theorem scale_repr (r : R) (s : S) (x : H) (n : ℕ)
    (hx : O.σ ^ n • x.val = 0) (hs : π ^ n ∣ r - O.f s) :
    (scale O H stable tors r x).val = s • x.val :=
  (scale_at O H stable tors r x n hx).trans (O.act_eq n r s hs x.val hx)

theorem scale_order (s : S) (x : H) :
    (scale O H stable tors (O.f s) x).val = s • x.val :=
  scale_repr O H stable tors _ _ x _ (tors x).choose_spec (by rw [sub_self]; exact dvd_zero _)

@[instance_reducible] noncomputable def module : Module R H where
  smul := scale O H stable tors
  one_smul x := Subtype.ext (by
    have h := scale_order O H stable tors 1 x
    rw [map_one,one_smul] at h
    exact h)
  mul_smul r s x := by
    obtain ⟨n,h⟩ := tors x
    have h' : O.σ ^ n • (scale O H stable tors s x).val = 0 := by
      rw [scale_at O H stable tors _ _ n h,smul_comm,h,smul_zero]
    apply Subtype.ext
    change (scale O H stable tors (r*s) x).val =
      (scale O H stable tors r (scale O H stable tors s x)).val
    rw [scale_at O H stable tors _ _ n h,scale_at O H stable tors _ _ n h',
      scale_at O H stable tors _ _ n h]
    exact O.act_mul _ _ _ _ h
  smul_zero r := Subtype.ext (smul_zero _)
  smul_add r x y := by
    obtain ⟨n,hn⟩ := tors x
    obtain ⟨m,hm⟩ := tors y
    have hx := higher O (le_max_left n m) hn
    have hy := higher O (le_max_right n m) hm
    have h : O.σ ^ max n m • (x+y).val = 0 := by
      rw [AddSubgroup.coe_add,smul_add,hx,hy,zero_add]
    apply Subtype.ext
    change (scale O H stable tors r (x+y)).val =
      (scale O H stable tors r x).val + (scale O H stable tors r y).val
    rw [scale_at O H stable tors _ _ _ h,scale_at O H stable tors _ _ _ hx,
      scale_at O H stable tors _ _ _ hy,AddSubgroup.coe_add,smul_add]
  add_smul r s x := Subtype.ext (O.act_add _ _ _ _ (tors x).choose_spec)
  zero_smul x := Subtype.ext (by
    have h := scale_order O H stable tors 0 x
    rw [map_zero,zero_smul] at h
    exact h)

end ECPoints.Global.NorthBridge.PrimaryOrder

#print axioms ECPoints.Global.NorthBridge.PrimaryOrder.scale_repr
#print axioms ECPoints.Global.NorthBridge.PrimaryOrder.module
