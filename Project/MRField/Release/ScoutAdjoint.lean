import MRField.Release.ScoutRight

/-!
# Transpose shifts on the trace kernel

Transposing a translated difference preserves surjectivity and the
power kernels. These facts only use invertibility of the translation.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
namespace MRScout.Adjoint
open MRField Orbit MRScout.Normal MRScout.Test Function
open scoped Classical
variable {M Z C : Type} [AddCommGroup M] [AddCommGroup Z] [CommGroup C] [Fintype C]
    {H : Subgroup C} {n : ℕ} {b : M → M → Z}
local notation "S" => shift H M
local notation "U" => integral H M

theorem annihilated {x : M} (hx : n • x = 0) (f : AddMonoid.End M) : n • f x = 0 := by
  rw [← map_nsmul,hx,map_zero]

theorem cancel (t : C) (x : U) : S t (S t⁻¹ x) = x := by
  rw [← end_mul,← map_mul,mul_inv_cancel,map_one]
  rfl

theorem reverse (t : C) (x : U) : S t x - x = -S t (S t⁻¹ x - x) := by
  rw [map_sub,cancel,neg_sub]

theorem reverse_pow (t : C) (r : ℕ) :
    (S t - 1) ^ r = (- S t) ^ r * (S t⁻¹ - 1) ^ r := by
  have hc : Commute (- S t) (S t⁻¹ - 1) :=
    (((Commute.all t t⁻¹).map S).neg_left).sub_right (Commute.one_right _)
  rw [← hc.mul_pow]
  exact congrArg (· ^ r) (AddMonoidHom.ext (reverse t))

theorem onto (t : C) (hs : Surjective (S t - 1 : AddMonoid.End U)) :
    Surjective (S t⁻¹ - 1 : AddMonoid.End U) := by
  intro x
  obtain ⟨y,hy⟩ := hs (-S t x)
  refine ⟨y,?_⟩
  have e : S t (S t⁻¹ y - y) = S t x := neg_injective ((reverse t y).symm.trans hy)
  have inv (v : U) : S t⁻¹ (S t v) = v := by simpa using cancel t⁻¹ v
  exact (inv _).symm.trans ((congrArg (S t⁻¹) e).trans (inv _))

theorem kernel (t : C) (r : ℕ) (x : U) (hx : ((S t⁻¹ - 1) ^ r) x = 0) :
    ((S t - 1) ^ r) x = 0 := by
  rw [reverse_pow,end_mul,hx,map_zero]

theorem move (t : C) (x y : U) : total b (S t x) y = total b x (S t⁻¹ y) := by
  have he := translate (b := b) x (S t⁻¹ y) t
  rwa [cancel] at he

theorem diff (hb : Form n b) (t : C) (x y : U) (hx : n • x = 0) (hy : n • y = 0) :
    total b ((S t - 1) x) y = total b x ((S t⁻¹ - 1) y) := by
  change total b (S t x - x) y = total b x (S t⁻¹ y - y)
  rw [left_sub hb _ _ _ (annihilated hx (S t)) hx hy,
    right_sub hb _ _ _ hx (annihilated hy (S t⁻¹)) hy,move]

theorem diff_pow (hb : Form n b) (t : C) (r : ℕ) (x y : U)
    (hx : n • x = 0) (hy : n • y = 0) :
    total b (((S t - 1) ^ r) x) y = total b x (((S t⁻¹ - 1) ^ r) y) := by
  induction r generalizing y with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ r ih =>
    rw [pow_succ' (S t - 1) r,pow_succ (S t⁻¹ - 1) r,end_mul,end_mul,
      diff hb t _ _ (annihilated hx ((S t - 1) ^ r)) hy,ih _ (annihilated hy (S t⁻¹ - 1))]

variable (p a : ℕ) [Fact p.Prime]
local notation "V" => Points p a M
local notation "B" => block p a M
local notation "R" => shift (LastStep p a) M (rot p a)
local notation "D" => delta p a M

def star (M : Type) [AddCommGroup M] : AddMonoid.End (Points p a M) :=
  shift (LastStep p a) M (generator (p^(a+1)))⁻¹ - 1

def other (M : Type) [AddCommGroup M] : AddMonoid.End (Points p a M) :=
  1 - shift (LastStep p a) M (rot p a)

theorem other_onto (hs : Surjective B) : Surjective (other p a M) := by
  have h : Surjective (shift (LastStep p a) M (rot p a)⁻¹ - 1 : AddMonoid.End V) := by
    intro x
    obtain ⟨y,hy⟩ := hs (-x)
    exact ⟨y,(neg_sub _ _).symm.trans ((congrArg Neg.neg hy).trans (neg_neg _))⟩
  have o := onto (rot p a)⁻¹ h
  rw [inv_inv] at o
  intro x
  obtain ⟨y,hy⟩ := o (-x)
  exact ⟨y,(neg_sub _ _).symm.trans ((congrArg Neg.neg hy).trans (neg_neg _))⟩

theorem bound {r : ℕ} (w : V) (hw : p^r • other p a M w = 0) :
    p^(r+1) • w = 0 := by
  have e : B w = -shift (LastStep p a) M (rot p a)⁻¹ (other p a M w) := by
    change w - shift (LastStep p a) M (rot p a)⁻¹ w =
      -shift (LastStep p a) M (rot p a)⁻¹ (w - R w)
    have inv : shift (LastStep p a) M (rot p a)⁻¹ (R w) = w := by
      simpa using cancel (rot p a)⁻¹ w
    rw [map_sub,inv,neg_sub]
  apply second_kill
  rw [e,smul_neg,← map_nsmul,hw,map_zero,neg_zero]

theorem other_move (hb : Form n b) (x y : V) (hx : n • x = 0) (hy : n • y = 0) :
    total b (other p a M x) y = total b x (B y) := by
  change total b (x - R x) y = total b x (y - shift (LastStep p a) M (rot p a)⁻¹ y)
  rw [left_sub hb _ _ _ hx (annihilated hx _) hy,
    right_sub hb _ _ _ hx hy (annihilated hy _),move]

theorem commute : Commute (block p a M) (star p a M) := by
  have c : Commute (shift (LastStep p a) M (rot p a)⁻¹)
      (shift (LastStep p a) M (generator (p^(a+1)))⁻¹) :=
    (Commute.all _ _).map (shift (LastStep p a) M)
  exact ((Commute.one_left _).sub_left c).sub_right (Commute.one_right _)

end MRScout.Adjoint
#print axioms MRScout.Adjoint.diff_pow
#print axioms MRScout.Adjoint.other_onto
#print axioms MRScout.Adjoint.bound
