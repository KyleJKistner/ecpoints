import Bridge.PowerProduct

/-!
# Lifting and independence of choices over a full p-power layer

No linear splitting of relative torsion is needed. All differences of
lifts are killed by H and are therefore π^m multiples within that very
same finite torsion layer.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5200
namespace ECPoints.Global.PrimitivePair
open ECPoints.RelativeTwist ECPoints.PrimePowerSwitch
open ECPoints.PadicChart Function
open scoped Fin.CommRing Classical

variable {p q N : ℕ} [NeZero N] [NeZero q] (h : N = q*p)
  {A : Type} [AddCommGroup A]
local notation "M" => Tuples (kernel h) A
local notation "T" => translate (A := A) (kernel h) 1
local notation "R" => translate (A := A) (kernel h) 1 ^ q

open ECPoints.PadicChart.TupleLevel (tor killed)
variable (m : ℕ)
local notation "n" => p^(m+1)
local notation "Aₙ" => tor A (p^(m+1))
local notation "V" => Tuples (kernel h) (tor A (p^(m+1)))

def up : (V) →+ (M) := toTuple (kernel h) (Aₙ).subtype

lemma up_val (x : V) (i : Fin N) : (up h m x).val i = (x.val i).val := rfl

lemma up_inj : Injective (up (A := A) h m) := toTuple_injective _ Subtype.val_injective

lemma up_shift (j : Fin N) (x : V) :
    up h m (translate (kernel h) j x) = translate (kernel h) j (up h m x) := rfl

lemma up_pi (x : V) : up h m (pi h x) = pi h (up h m x) :=
  map_sub (up h m) _ _

lemma up_pi_pow (x : V) (i : ℕ) : up h m ((pi h ^ i) x) = (pi h ^ i) (up h m x) := by
  induction i with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ i ih =>
    rw [pow_succ' (pi (A := Aₙ) h),pow_succ' (pi (A := A) h)]
    exact (up_pi h m _).trans (congrArg (pi h) ih)

lemma up_H (x : V) : up h m (H h m x) = H h m (up h m x) :=
  map_H h _ (up_shift h m 1) _ _

lemma up_D (x : V) : up h m (D h m x) = D h m (up h m x) :=
  map_D h _ (up_shift h m 1) _ _

lemma killed_all (x : V) : (n) • x = 0 := by
  apply up_inj h m
  rw [map_nsmul,map_zero]
  exact Subtype.ext (funext fun i => killed (x.val i))

lemma up_of_killed (x : M) (hx : (n) • x = 0) : ∃ z : V, up h m z = x := by
  let z : Fin N → (Aₙ) := fun i => ⟨x.val i,by
    erw [AddMonoidHom.mem_ker,AddMonoid.End.natCast_apply]
    exact congrFun (congrArg Subtype.val hx) i⟩
  refine ⟨⟨z,fun i => ?_⟩,rfl⟩
  apply (Aₙ).subtype_injective
  rw [map_sum,map_zero]
  exact x.property i


variable (div : ∀ x : Tuples (kernel h) A, ∃ y, p • y = x)

include div in
lemma multiples (x : M) (i : ℕ) : ∃ y, p^i • y = x := by
  induction i with
  | zero => exact ⟨x,by rw [pow_zero,one_smul]⟩
  | succ i ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hz⟩ := div y
    exact ⟨z,by rw [pow_succ,mul_smul,hz,hy]⟩

include div in
lemma onto (x : M) : ∃ y, H h m y = x := by
  obtain ⟨y,hy⟩ := multiples h div x (m+1)
  exact ⟨(pi h ^ m) y,(H_pi h m y).trans hy⟩

include div in
lemma lift (x : M) (hx : (pi h ^ m) x = 0) :
    ∃ z : V, up h m (H h m z) = x := by
  obtain ⟨y,rfl⟩ := onto h m div x
  obtain ⟨z,rfl⟩ := up_of_killed h m y ((pi_H h m y).symm.trans hx)
  exact ⟨z,up_H h m _⟩

include div in
lemma kernel_H (x : V) (hx : H h m x = 0) :
    ∃ z : V, (pi h ^ m) z = x := by
  obtain ⟨y,hy⟩ := multiples h div (up h m x) (m+1)
  have kill : (n) • H h m y = 0 := by
    rw [← map_nsmul,hy,← up_H,hx,map_zero]
  obtain ⟨z,hz⟩ := up_of_killed h m _ kill
  refine ⟨z,up_inj h m ?_⟩
  rw [up_pi_pow,hz,pi_H,hy]

include div in
lemma compare {Z : Type*} [AddCommGroup Z] (e : (Aₙ) →+ (Aₙ) →+ Z)
    (x y z : V) (he : up h m (H h m x) = up h m (H h m y)) :
    pair h e m x z = pair h e m y z := by
  obtain ⟨w,hw⟩ := kernel_H h m div (x-y) (by rw [map_sub,sub_eq_zero]; exact up_inj h m he)
  rw [← sub_eq_zero,← pair_sub,← hw]
  exact radical h e m w z (killed_all h m z)

end ECPoints.Global.PrimitivePair

#print axioms ECPoints.Global.PrimitivePair.lift
#print axioms ECPoints.Global.PrimitivePair.compare
