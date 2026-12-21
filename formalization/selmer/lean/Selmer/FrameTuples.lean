import Selmer.FrameAugment

/-!
# The zero-sum subgroup and cyclic rotation

The concrete subgroup of tuples with zero sum carries a rotation of
order dividing p. Its geometric series vanishes. Integer-valued tuples
are separated by divisibility by powers of p.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic

def normZero (p : ℕ) (E : Type*) [AddCommGroup E] : AddSubgroup (Fin p → E) where
  carrier := {x | ∑ i, x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ∑ i, x i = 0 at hx
    change ∑ i, y i = 0 at hy
    change ∑ i, (x i + y i) = 0
    rw [Finset.sum_add_distrib,hx,hy,zero_add]
  neg_mem' := by
    intro x hx
    change ∑ i, x i = 0 at hx
    change ∑ i, -x i = 0
    rw [Finset.sum_neg_distrib,hx,neg_zero]

abbrev Tuples (p : ℕ) (E : Type*) [AddCommGroup E] := ↥(normZero p E)

variable (p : ℕ) (E : Type*) [AddCommGroup E] [NeZero p]

def rotate : AddMonoid.End (Tuples p E) where
  toFun x := ⟨fun i => x.val (i+1),
    (Equiv.sum_comp (Equiv.addRight (1 : Fin p)) x.val).trans x.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem rotate_apply (x : Tuples p E) (i : Fin p) :
    (rotate p E x).val i = x.val (i+1) := rfl

theorem rotate_pow_apply (n : ℕ) (x : Tuples p E) (i : Fin p) :
    ((rotate p E ^ n) x).val i = x.val (i + (n : Fin p)) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change (rotate p E ((rotate p E ^ n) x)).val i = _
    rw [rotate_apply,ih,Nat.cast_succ,add_assoc,add_comm (1 : Fin p)]

theorem rotate_pow : rotate p E ^ p = 1 := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  funext i
  rw [rotate_pow_apply,Fin.natCast_self,add_zero]
  rfl

theorem rotate_sum : ∑ i ∈ Finset.range p, rotate p E ^ i = 0 := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  funext i
  let get : AddMonoid.End (Tuples p E) →+ E :=
    AddMonoidHom.mk' (fun t => (t x).val i) (fun _ _ => rfl)
  change get (∑ j ∈ Finset.range p, rotate p E ^ j) = 0
  rw [map_sum,Finset.sum_range]
  change ∑ j : Fin p, ((rotate p E ^ j.val) x).val i = 0
  simp only [rotate_pow_apply,Fin.cast_val_eq_self]
  exact (Equiv.sum_comp (Equiv.addLeft i) x.val).trans x.property

variable {p} {J k : Type*} [CommRing J] [StarRing J] [Field k]

def tuples (C : Cyclo.Data J k p) [Module C.order (Tuples p E)]
    (rot : ∀ x : Tuples p E, C.rootInOrder • x = rotate p E x) :
    Augment C E (Tuples p E) where
  coord := (normZero p E).subtype
  inj := Subtype.val_injective
  sum_zero a := a.property
  onto y h := ⟨⟨y,h⟩,rfl⟩
  root a i := by rw [rot]; rfl

omit [NeZero p] in
theorem tuples_separated (x : Tuples p ℤ) (hp : 1 < p)
    (div : ∀ n : ℕ, ∃ y : Tuples p ℤ, x = (p^n : ℕ) • y) : x = 0 := by
  apply Subtype.ext
  funext i
  change x.val i = 0
  by_contra nz
  let n := (x.val i).natAbs
  obtain ⟨y,hy⟩ := div n
  have dvd : ((p^n : ℕ) : ℤ) ∣ x.val i := by
    refine ⟨y.val i,?_⟩
    rw [hy,AddSubgroup.coe_nsmul,Pi.smul_apply,nsmul_eq_mul]
  have low := Int.natAbs_le_of_dvd_ne_zero dvd nz
  rw [Int.natAbs_natCast] at low
  exact (Nat.not_le.mpr (Nat.lt_pow_self (n := n) hp)) low

end Selmer.SwitchRing.Frame.Arithmetic

#print axioms Selmer.SwitchRing.Frame.Arithmetic.rotate_pow
#print axioms Selmer.SwitchRing.Frame.Arithmetic.rotate_sum
#print axioms Selmer.SwitchRing.Frame.Arithmetic.tuples
#print axioms Selmer.SwitchRing.Frame.Arithmetic.tuples_separated
