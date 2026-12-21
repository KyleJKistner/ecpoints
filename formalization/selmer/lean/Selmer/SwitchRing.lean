import Selmer.ProjectiveTablesRing

/-!
# The finite group algebra of a set of switches

For a finite abelian group we use all coefficient functions with convolution.
The involution conjugates the coefficients and inverts the group elements.
A character gives a split surjective evaluation at the coefficient ring.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing

/-- The group algebra on a finite group, represented by its coefficients. -/
def GroupRing (R G : Type*) := G → R

variable {R G : Type*} [CommRing R] [CommGroup G] [Fintype G] [DecidableEq G]

instance : AddCommGroup (GroupRing R G) := inferInstanceAs (AddCommGroup (G → R))
instance [Finite R] : Finite (GroupRing R G) := inferInstanceAs (Finite (G → R))

def coeff (x : GroupRing R G) : G → R := x

omit [CommRing R] [CommGroup G] [Fintype G] [DecidableEq G] in
@[ext] theorem ext {x y : GroupRing R G} (h : ∀ g, coeff x g = coeff y g) : x = y :=
  funext h

omit [CommGroup G] [Fintype G] [DecidableEq G] in
@[simp] theorem coeff_zero (g : G) : coeff (0 : GroupRing R G) g = 0 := rfl
omit [CommGroup G] [Fintype G] [DecidableEq G] in
@[simp] theorem coeff_add (x y : GroupRing R G) (g : G) :
    coeff (x + y) g = coeff x g + coeff y g := rfl

/-- A single group element with coefficient a. -/
def term (g : G) (a : R) : GroupRing R G := fun h => if h = g then a else 0

omit [CommGroup G] [Fintype G] in
@[simp] theorem coeff_term (g h : G) (a : R) :
    coeff (term g a) h = if h = g then a else 0 := rfl

omit [CommGroup G] in
theorem expansion (x : GroupRing R G) : ∑ g, term g (coeff x g) = x := by
  apply ext
  intro h
  change (∑ g, (fun i => if i = g then coeff x g else 0) : G → R) h = coeff x h
  rw [Finset.sum_apply]
  simp

@[elab_as_elim] theorem induction_on {P : GroupRing R G → Prop} (x : GroupRing R G)
    (single : ∀ g a, P (term g a))
    (add : ∀ y z, P y → P z → P (y + z)) : P x := by
  have h : P 0 := by
    have e : term (1 : G) (0 : R) = 0 := by ext; simp
    rw [← e]
    exact single _ _
  rw [← expansion x]
  exact Finset.sum_induction _ _ add h (fun g _ => single _ _)

instance : One (GroupRing R G) := ⟨term 1 1⟩

instance : Mul (GroupRing R G) :=
  ⟨fun x y g => ∑ h, coeff x h * coeff y (h⁻¹ * g)⟩

omit [DecidableEq G] in
theorem coeff_mul (x y : GroupRing R G) (g : G) :
    coeff (x * y) g = ∑ h, coeff x h * coeff y (h⁻¹ * g) := rfl

theorem term_mul (g h : G) (a b : R) :
    term g a * term h b = term (g*h) (a*b) := by
  apply ext
  intro i
  rw [coeff_mul,Finset.sum_eq_single_of_mem g (Finset.mem_univ _)]
  · simp [inv_mul_eq_iff_eq_mul]
  · intro j _ hj
    simp [hj]

omit [DecidableEq G] in
private theorem dist (x y z : GroupRing R G) : x * (y+z) = x*y + x*z := by
  ext
  simp only [coeff_mul,coeff_add,mul_add,Finset.sum_add_distrib]

omit [DecidableEq G] in
private theorem dist' (x y z : GroupRing R G) : (x+y) * z = x*z + y*z := by
  ext
  simp only [coeff_mul,coeff_add,add_mul,Finset.sum_add_distrib]

private theorem comm (x y : GroupRing R G) : x*y = y*x := by
  induction x using induction_on with
  | add x z hx hz => rw [dist',dist,hx,hz]
  | single g a =>
    induction y using induction_on with
    | add y z hy hz => rw [dist,dist',hy,hz]
    | single h b => rw [term_mul,term_mul,mul_comm g h,mul_comm a b]

private theorem assoc (x y z : GroupRing R G) : x*y*z = x*(y*z) := by
  induction x using induction_on with
  | add x t hx ht => rw [dist',dist',dist' x t,hx,ht]
  | single g a =>
    induction y using induction_on with
    | add y t hy ht => rw [dist,dist',dist' y t,dist,hy,ht]
    | single h b =>
      induction z using induction_on with
      | add z t hz ht => rw [dist,dist (term h b),dist,hz,ht]
      | single i c => simp only [term_mul,mul_assoc]

private theorem identity (x : GroupRing R G) : 1*x = x := by
  induction x using induction_on with
  | add y z hy hz => rw [dist,hy,hz]
  | single g a =>
    change term 1 1 * term g a = _
    rw [term_mul,one_mul,one_mul]

instance : CommRing (GroupRing R G) where
  left_distrib := dist
  right_distrib := dist'
  zero_mul x := by ext; simp [coeff_mul]
  mul_zero x := by ext; simp [coeff_mul]
  mul_comm := comm
  mul_assoc := assoc
  one_mul := identity
  mul_one x := (comm x 1).trans (identity x)

/-- The constant coefficient inclusion. -/
def scalar (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] :
    R →+* GroupRing R G where
  toFun := term 1
  map_one' := rfl
  map_zero' := by ext; simp
  map_add' a b := by ext i; by_cases h : i = 1 <;> simp [h]
  map_mul' a b := by rw [term_mul,one_mul]

instance : Algebra R (GroupRing R G) := (scalar G).toAlgebra

/-- The group elements in the algebra. -/
def gen (R : Type*) [CommRing R] : G →* GroupRing R G where
  toFun g := term g 1
  map_one' := rfl
  map_mul' g h := by rw [term_mul,one_mul]

theorem term_eq (g : G) (a : R) : term g a = scalar G a * gen R g := by
  change term g a = term 1 a * term g 1
  rw [term_mul,one_mul,mul_one]

variable (χ : G →* R)

private def read : GroupRing R G →+ R where
  toFun x := ∑ g, coeff x g * χ g
  map_zero' := by simp
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]

private theorem read_term (g : G) (a : R) : read χ (term g a) = a * χ g := by
  change (∑ h, coeff (term g a) h * χ h) = _
  rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ _)]
  · simp
  · intro h _ hh; simp [hh]

/-- Character evaluation with the convention that [g] maps to χ(g). -/
def eval : GroupRing R G →+* R where
  __ := read χ
  map_one' := by
    change read χ (term 1 1) = _
    rw [read_term,map_one,one_mul]
  map_mul' x y := by
    change read χ (x*y) = read χ x * read χ y
    induction x using induction_on with
    | add x z hx hz => rw [add_mul,map_add,map_add,add_mul,hx,hz]
    | single g a =>
      induction y using induction_on with
      | add y z hy hz => rw [mul_add,map_add,map_add,mul_add,hy,hz]
      | single h b =>
        rw [term_mul,read_term,read_term,read_term,map_mul]
        ac_rfl

@[simp] theorem eval_term (g : G) (a : R) : eval χ (term g a) = a * χ g :=
  read_term χ g a

@[simp] theorem eval_scalar (a : R) : eval χ (scalar G a) = a := by
  change eval χ (term 1 a) = a
  rw [eval_term,map_one,mul_one]

@[simp] theorem eval_gen (g : G) : eval χ (gen R g) = χ g := by
  change eval χ (term g 1) = χ g
  rw [eval_term,one_mul]

theorem eval_surjective : Function.Surjective (eval χ) :=
  fun a => ⟨scalar G a, eval_scalar χ a⟩

/-- The augmentation sends every group element to one. -/
def aug (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] :
    GroupRing R G →+* R := eval (1 : G →* R)

@[simp] theorem aug_term (g : G) (a : R) : aug G (term g a) = a := by
  simp [aug]

section Star
variable [StarRing R]

instance : Star (GroupRing R G) := ⟨fun x g => star (coeff x g⁻¹)⟩

private theorem conjugate_add (x y : GroupRing R G) :
    star (x+y) = star x + star y := by
  apply ext
  exact fun g => star_add (coeff x g⁻¹) (coeff y g⁻¹)

omit [Fintype G] in
@[simp] theorem star_term (g : G) (a : R) : star (term g a) = term g⁻¹ (star a) := by
  apply ext
  intro h
  change star (coeff (term g a) h⁻¹) = _
  by_cases e : h = g⁻¹
  · simp [e]
  · have ne : h⁻¹ ≠ g := fun e' => e (by rw [← e', inv_inv])
    simp [e,ne]

instance : StarRing (GroupRing R G) where
  star_involutive x := by
    apply ext
    intro g
    change star (star (coeff x g⁻¹⁻¹)) = coeff x g
    rw [inv_inv,star_star]
  star_add := conjugate_add
  star_mul x y := by
    induction x using induction_on with
    | add x z hx hz =>
      rw [add_mul,conjugate_add,conjugate_add,mul_add,hx,hz]
    | single g a =>
      induction y using induction_on with
      | add y z hy hz =>
        rw [mul_add,conjugate_add,conjugate_add,add_mul,hy,hz]
      | single h b => rw [term_mul,star_term,star_term,star_term,term_mul,mul_inv_rev,star_mul]

@[simp] theorem star_gen (g : G) : star (gen R g) = gen R g⁻¹ := by
  change star (term g (1 : R)) = term g⁻¹ 1
  rw [star_term,star_one]

@[simp] theorem star_scalar (a : R) : star (scalar G a) = scalar G (star a) := by
  change star (term 1 a : GroupRing R G) = term 1 (star a)
  rw [star_term,inv_one]

theorem eval_star (unitary : ∀ g, χ g⁻¹ = star (χ g)) (x : GroupRing R G) :
    eval χ (star x) = star (eval χ x) := by
  induction x using induction_on with
  | add x y hx hy => rw [star_add,map_add,map_add,star_add,hx,hy]
  | single g a => rw [star_term,eval_term,eval_term,unitary,star_mul,mul_comm]

end Star

end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.term_mul
#print axioms Selmer.SwitchRing.eval_gen
#print axioms Selmer.SwitchRing.eval_surjective
#print axioms Selmer.SwitchRing.eval_star
