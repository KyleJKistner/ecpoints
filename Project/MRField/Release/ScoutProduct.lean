import MRField.Release.ScoutLift
import MRField.Release.ScoutCentral

/-!
# The radical calculation only needs bilinearity at torsion points

The factor set is not required to define a bilinear map on geometric
points. Its commutator on N-torsion is enough. We keep the pairing
in its native target and group the terms by the last-step cosets.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4500

namespace MRScout.Normal
open MRField Orbit DiscreteAction Function
open scoped Classical
variable {M Z U : Type} [AddCommGroup M] [AddCommGroup Z] [CommGroup U] {n : ℕ}

structure Form (n : ℕ) (b : M → M → Z) : Prop where
  left (x y z) : n • x = 0 → n • y = 0 → n • z = 0 →
    b (x+y) z = b x z + b y z
  right (x y z) : n • x = 0 → n • y = 0 → n • z = 0 →
    b x (y+z) = b x y + b x z

theorem comm_form {F : M → M → U} (h : Central.Factor n F) :
    Form n (fun x y => Additive.ofMul (Central.comm F x y)) := by
  let f (x y) := Additive.ofMul (F x y)
  have c (x y z) (hy : n • y = 0) (hz : n • z = 0) :
      f x y + f (x+y) z = f x (y+z) + f y z :=
    congrArg Additive.ofMul (h x y z hy hz)
  have l (x y z) (hx : n • x = 0) (hy : n • y = 0) (hz : n • z = 0) :
      f (x+y) z - f z (x+y) = (f x z - f z x) + (f y z - f z y) := by
    have e := c x z y hz hy
    rw [add_comm z y,add_comm x z] at e
    rw [eq_sub_of_add_eq' (c x y z hy hz),eq_sub_of_add_eq (c z x y hx hy).symm,
      eq_sub_of_add_eq' e]
    abel
  refine ⟨l,fun x y z hx hy hz => ?_⟩
  change f x (y+z) - f (y+z) x = (f x y - f y x) + (f x z - f z x)
  rw [← neg_sub, l y z x hy hz hx]
  abel

variable {b : M → M → Z} (hb : Form n b)
include hb

theorem sum_level {I : Type} [Fintype I] (f : I → M) (y : M)
    (hx : ∀ i, n • f i = 0) (hy : n • y = 0) :
    b (∑ i, f i) y = ∑ i, b (f i) y := by
  have hz : b 0 y = 0 := by
    have e := hb.left 0 0 y (smul_zero _) (smul_zero _) hy
    rw [zero_add] at e
    exact add_left_cancel ((add_zero (b 0 y)).trans e).symm
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa using hz
  | @insert i t hi ih =>
    have ht : n • ∑ j ∈ t, f j = 0 := by rw [Finset.smul_sum]; simp [hx]
    rw [Finset.sum_insert hi,Finset.sum_insert hi,hb.left _ _ _ (hx i) ht hy,ih]

variable {C : Type} [CommGroup C] [Fintype C] {H : Subgroup C}
omit hb in
def total (b : M → M → Z) (x y : integral H M) := ∑ i, b (x.val i) (y.val i)

omit hb in
theorem coord {x : integral H M} (hx : n • x = 0) (i : C) : n • x.val i = 0 :=
  congrFun (congrArg Subtype.val hx) i

theorem left_add (x y z : integral H M) (hx : n • x = 0) (hy : n • y = 0) (hz : n • z = 0) :
    total b (x+y) z = total b x z + total b y z := by
  rw [total,total,total,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hb.left _ _ _ (coord hx i) (coord hy i) (coord hz i)

theorem right_add (x y z : integral H M) (hx : n • x = 0) (hy : n • y = 0) (hz : n • z = 0) :
    total b x (y+z) = total b x y + total b x z := by
  rw [total,total,total,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hb.right _ _ _ (coord hx i) (coord hy i) (coord hz i)

theorem left_sub (x y z : integral H M) (hx : n • x = 0) (hy : n • y = 0) (hz : n • z = 0) :
    total b (x-y) z = total b x z - total b y z := by
  apply eq_sub_of_add_eq
  rw [← left_add hb _ _ _ (by rw [smul_sub,hx,hy,sub_zero]) hy hz,sub_add_cancel]

theorem right_sub (x y z : integral H M) (hx : n • x = 0) (hy : n • y = 0) (hz : n • z = 0) :
    total b x (y-z) = total b x y - total b x z := by
  apply eq_sub_of_add_eq
  rw [← right_add hb _ _ _ hx (by rw [smul_sub,hy,hz,sub_zero]) hz,sub_add_cancel]

omit hb in
theorem translate (x y : integral H M) (t : C) :
    total b (shift H M t x) (shift H M t y) = total b x y :=
  Equiv.sum_comp (Equiv.mulLeft t) (fun i => b (x.val i) (y.val i))

theorem fixed_total (x y : integral H M) (hx : n • x = 0) (hy : n • y = 0)
    (inv : ∀ t : H, shift H M t.val y = y) : total b x y = 0 := by
  let q := QuotientGroup.mk' H
  obtain ⟨s,hs⟩ := (QuotientGroup.mk'_surjective H).hasRightInverse
  let pts : (C ⧸ H) × H → C := fun z => z.2.val * s z.1
  have onto : Surjective pts := by
    intro i
    have h : i * (s (q i))⁻¹ ∈ H := by
      rw [← QuotientGroup.eq_one_iff]
      change q _ = _
      rw [map_mul,map_inv,show q (s (q i)) = q i from hs _,mul_inv_cancel]
    exact ⟨(q i,⟨_,h⟩),inv_mul_cancel_right _ _⟩
  have at_pt (v) (t : H) : q (pts (v,t)) = v := by
    have h : q t.val = 1 := (QuotientGroup.eq_one_iff _).mpr t.property
    change q (t.val * s v) = _
    rw [map_mul,h,one_mul]
    exact hs v
  have inj : Injective pts := by
    rintro ⟨u,i⟩ ⟨v,j⟩ eq
    have e : u = v := (at_pt u i).symm.trans ((congrArg q eq).trans (at_pt v j))
    subst v
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel eq))
  let E := Equiv.ofBijective pts ⟨inj,onto⟩
  rw [total,← Equiv.sum_comp E (fun i => b (x.val i) (y.val i)),Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun v _ => ?_
  change (∑ i : H, b (x.val (i.val * s v)) (y.val (i.val * s v))) = 0
  have e (i : H) : y.val (i.val * s v) = y.val (s v) :=
    congrFun (congrArg Subtype.val (inv i)) _
  simp_rw [e]
  rw [← sum_level hb _ _ (fun i => coord hx _) (coord hy _)]
  have tr : ∑ i : H, x.val (i.val * s v) = 0 := x.property _
  rw [tr]
  have hz := hb.left 0 0 _ (smul_zero _) (smul_zero _) (coord hy (s v))
  rw [zero_add] at hz
  exact add_left_cancel ((add_zero _).trans hz).symm

end MRScout.Normal
#print axioms MRScout.Normal.comm_form
#print axioms MRScout.Normal.fixed_total
