import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Abel

/-!
# Polarizing a central extension without a choice of lifts

F is a factor set for the translations by n-torsion. Its first argument
can be an arbitrary geometric point. The second one only has to have
the indicated exponent. No nondegeneracy assumption is used.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace MRScout.Central
variable {M U : Type} [AddCommGroup M] [CommGroup U] {n : ℕ}

def Factor (n : ℕ) (F : M → M → U) : Prop :=
  ∀ a x y, n • x = 0 → n • y = 0 →
    F a x * F (a + x) y = F a (x + y) * F x y

def comm (F : M → M → U) (x y : M) := F x y / F y x

def theta (F : M → M → U) (a b x y : M) : U :=
  F (a+b) (x+y) * F y x / (F a x * F b y)

variable {F : M → M → U}

theorem interchange (h : Factor n F) (x y r s : M)
    (hx : n • x = 0) (hr : n • r = 0) (hs : n • s = 0) :
    F y x * F (x+y) (r+s) * F s r =
      F y (x+s+r) * F x s * F (x+s) r := by
  rw [add_comm x y,add_comm r s,h y x _ hx (by rw [smul_add,hs,hr,add_zero]),
    mul_assoc,← h x s r hs hr, add_assoc x s, ← mul_assoc]

theorem cup (h : Factor n F) (a b x y r s : M)
    (hx : n • x = 0) (hy : n • y = 0) (hr : n • r = 0) (hs : n • s = 0) :
    theta F a b x y * theta F (a+x) (b+y) r s / theta F a b (x+r) (y+s) =
      comm F x s := by
  let d (u v : M) := Additive.ofMul (F u v)
  have c (u v w : M) (hv : n • v = 0) (hw : n • w = 0) :
      d u v + d (u+v) w = d u (v+w) + d v w :=
    congrArg Additive.ofMul (h u v w hv hw)
  have p := c a x r hx hr
  have q := c b y s hy hs
  have t := c (a+b) (x+y) (r+s) (by rw [smul_add,hx,hy,add_zero])
    (by rw [smul_add,hr,hs,add_zero])
  have i : d y x + d (x+y) (r+s) + d s r =
      d y (x+s+r) + d x s + d (x+s) r :=
    congrArg Additive.ofMul (interchange h x y r s hx hr hs)
  have j : d y s + d (y+s) (x+r) + d x r =
      d y (x+s+r) + d s x + d (x+s) r := by
    rw [add_comm x s, add_comm y s,add_comm x r]
    exact congrArg Additive.ofMul (interchange h s y r x hs hr hx)
  apply Additive.ofMul.injective
  change (d (a+b) (x+y) + d y x - (d a x + d b y)) +
    (d (a+x+(b+y)) (r+s) + d s r - (d (a+x) r + d (b+y) s)) -
    (d (a+b) (x+r+(y+s)) + d (y+s) (x+r) - (d a (x+r) + d b (y+s))) =
    d x s - d s x
  rw [show a+x+(b+y) = a+b+(x+y) by abel, show x+r+(y+s) = x+y+(r+s) by abel]
  rw [eq_sub_of_add_eq' p,eq_sub_of_add_eq' q,eq_sub_of_add_eq' t]
  rw [eq_sub_of_add_eq' i,eq_sub_of_add_eq' (eq_sub_of_add_eq j)]
  abel

end MRScout.Central
#print axioms MRScout.Central.cup
