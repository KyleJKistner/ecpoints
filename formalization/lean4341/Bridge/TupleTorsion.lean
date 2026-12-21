import Bridge.TupleAdjoint
/-!
# A separating pairing on π^m-torsion

Over a p-divisible tuple group, quotienting the N-torsion source
by the common radical of the two variables produces an additive,
separating, rotation-invariant pairing with no basis choices.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
namespace ECPoints.PadicChart
open Filter Topology
open Selmer.SwitchRing.Frame.Arithmetic
open scoped Fin.CommRing Fin.NatCast
namespace TupleLevel
variable {p : ℕ} [NeZero p] {A : Type*} [AddCommGroup A]
local notation "M" => Tuples p A
local notation "R" => rotate p A
variable {C : Type*} [AddCommGroup C]
variable {m : ℕ}
local notation "T" => tor A (period p m)
local notation "W" => source p A m
local notation "L" => level p A m

section Descent
variable (e : tor A (period p m) →+ tor A (period p m) →+ C)
  (hs : ∀ x y, e x y = -e y x)
  (hp : Function.Surjective (fun x : Tuples p A => p • x))

include hs hp in
def first : L →+ W →+ C :=
  project.liftOfSurjective (project_surjective hp) ⟨raw p e m, by
    intro x hx
    apply AddMonoidHom.mem_ker.mpr
    exact AddMonoidHom.ext (raw_ker_left e hs m x ((project_eq_zero x).mp hx))⟩

lemma first_project (x : W) : first e hs hp (project x) = raw p e m x :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

include hs hp in
def form : L →+ L →+ C :=
  (project.liftOfSurjective (project_surjective hp)
    ⟨(first e hs hp).flip,by
      intro y hy
      apply AddMonoidHom.mem_ker.mpr
      apply AddMonoidHom.ext
      intro x
      obtain ⟨t,rfl⟩ := project_surjective hp x
      rw [AddMonoidHom.flip_apply,first_project]
      exact raw_ker e m y ((project_eq_zero y).mp hy) t⟩).flip

lemma form_project (x y : W) :
    form e hs hp (project x) (project y) = raw p e m x y := by
  unfold form
  rw [AddMonoidHom.flip_apply,AddMonoidHom.liftOfSurjective,
    AddMonoidHom.liftOfRightInverse_comp_apply]
  exact congrArg (fun f : W →+ C => f y) (first_project e hs hp x)

variable (hn : ∀ y, (∀ x, e x y = 0) → y = 0)

include hn in
lemma right_separates (y : L) (hy : ∀ x, form e hs hp x y = 0) : y = 0 := by
  obtain ⟨t,rfl⟩ := project_surjective hp y
  apply (project_eq_zero t).mpr
  apply raw_detect e hn m t
  intro x
  rw [← form_project e hs hp,hy]

include hn in
lemma left_separates (x : L) (hx : ∀ y, form e hs hp x y = 0) : x = 0 := by
  obtain ⟨t,rfl⟩ := project_surjective hp x
  apply (project_eq_zero t).mpr
  apply raw_detect_left e hs hn m t
  intro y
  rw [← form_project e hs hp,hx]
end Descent

section Action
variable (u : AddMonoid.End (Tuples p A))
  (hu : ∀ x : Tuples p A, u (rotate p A x) = rotate p A (u x))

include hu in
def act : AddMonoid.End L :=
  (u.comp (level p A m).subtype).codRestrict _ fun x => by
    apply AddMonoidHom.mem_ker.mpr
    change (pi p A ^ m) (u x.val) = 0
    erw [← pow_map u (map_pi u hu),show (pi p A ^ m) x.val = 0 from x.property,map_zero]

lemma act_val (x : L) : (act u hu x).val = u x.val := rfl

lemma act_project (x y : W) (h : u (up x) = up y) :
    act u hu (project x) = project y := by
  apply Subtype.ext
  rw [act_val,project_val,project_val]
  exact (map_H u hu m _).trans (congrArg (H p A m) h)
end Action


variable (p A m) in
def shift : AddMonoid.End L := act R (fun _ => rfl)

lemma shift_project (x : W) : shift p A m (project x) = project (rotate p T x) :=
  act_project R (fun _ => rfl) x _ rfl

lemma shift_pow_project (x : W) (n : ℕ) :
    (shift p A m ^ n) (project x) = project ((rotate p T ^ n) x) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih => rw [pow_succ',pow_succ',mul_apply,mul_apply,ih,shift_project]

lemma shift_pow_val (x : L) (n : ℕ) :
    ((shift p A m ^ n) x).val = (R ^ n) x.val := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply,mul_apply]
    exact congrArg R ih

lemma shift_order : shift p A m ^ p = 1 := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  erw [shift_pow_val,rotate_pow]
  rfl

lemma rotate_back (n : ℕ) (x : L) : ∃ y, (shift p A m ^ n) y = x := by
  have h : ∀ z : L, ∃ y, shift p A m y = z := by
    intro z
    have h1 : shift p A m * shift p A m ^ (p-1) = 1 := by
      rw [← pow_succ',Nat.sub_add_cancel (NeZero.one_le),shift_order]
    exact ⟨(shift p A m ^ (p-1)) z,by rw [← mul_apply,h1]; rfl⟩
  induction n generalizing x with
  | zero => exact ⟨x,by rw [pow_zero]; rfl⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := h x
    obtain ⟨w,hw⟩ := ih z
    exact ⟨w,by rw [pow_succ',mul_apply,hw,hz]⟩

section Rotation
variable (e : tor A (period p m) →+ tor A (period p m) →+ C)
  (hs : ∀ x y, e x y = -e y x)
  (hp : Function.Surjective (fun x : Tuples p A => p • x))

lemma shift_invariant (x y : L) : form e hs hp (shift p A m x) (shift p A m y) = form e hs hp x y := by
  obtain ⟨u,rfl⟩ := project_surjective hp x
  obtain ⟨v,rfl⟩ := project_surjective hp y
  rw [shift_project,shift_project,form_project,form_project,raw_shift]

lemma shift_pow_invariant (x y : L) (n : ℕ) :
    form e hs hp ((shift p A m ^ n) x) ((shift p A m ^ n) y) = form e hs hp x y := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ',mul_apply,mul_apply,shift_invariant,ih]

lemma transposition (x y : L) :
    form e hs hp x y = -form e hs hp y (((-shift p A m) ^ (m+1)) x) := by
  obtain ⟨u,rfl⟩ := project_surjective hp x
  obtain ⟨v,rfl⟩ := project_surjective hp y
  have h (n : ℕ) :
      ((-shift p A m) ^ n) (project u) = project (((-rotate p T) ^ n) u) := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply,mul_apply,ih]
      change -(shift p A m (project _)) = project (-(rotate p T _))
      rw [shift_project,map_neg]
  rw [h,form_project,form_project,raw_swap e hs]

def normalized (r : ℕ) : L →+ L →+ C :=
  AddMonoidHom.mk' (fun x => (form e hs hp x).comp (shift p A m ^ r))
    (fun x y => by rw [map_add]; rfl)

lemma normalized_apply (r : ℕ) (x y : L) :
    normalized e hs hp r x y = form e hs hp x ((shift p A m ^ r) y) := rfl


lemma normalized_shift (r : ℕ) (x y : L) :
    normalized e hs hp r (shift p A m x) (shift p A m y) = normalized e hs hp r x y := by
  rw [normalized_apply,normalized_apply,← mul_apply,← pow_succ,pow_succ',mul_apply,shift_invariant]

variable (hn : ∀ y, (∀ x, e x y = 0) → y = 0)

include hn in
lemma normalized_right (r : ℕ) (y : L) (hy : ∀ x, normalized e hs hp r x y = 0) : y = 0 := by
  have h := right_separates e hs hp hn ((shift p A m ^ r) y) hy
  apply right_separates e hs hp hn
  intro x
  rw [← shift_pow_invariant e hs hp x y r,h,map_zero]

include hn in
lemma normalized_left (r : ℕ) (x : L) (hx : ∀ y, normalized e hs hp r x y = 0) : x = 0 := by
  apply left_separates e hs hp hn
  intro y
  obtain ⟨z,rfl⟩ := rotate_back r y
  exact hx z

def halfStep (p m : ℕ) := ((p+1)/2) * (m+1)

lemma double_shift (h : Odd p) :
    shift p A m ^ (m+1) = shift p A m ^ halfStep p m * shift p A m ^ halfStep p m := by
  obtain ⟨k,hk⟩ := h
  have hh : halfStep p m + halfStep p m = (p+1)*(m+1) := by
    unfold halfStep
    rw [← add_mul,show (p+1)/2 + (p+1)/2 = p+1 by omega]
  rw [← pow_add,hh,pow_mul,pow_succ (shift p A m) p,shift_order,one_mul]

lemma odd_neg_apply {B : Type*} [AddCommGroup B] (f : AddMonoid.End B)
    {n : ℕ} (h : Odd n) (x : B) : ((-f)^n) x = -((f^n) x) := by
  have h' : (-f)^n = -(f^n) := h.neg_pow f
  rw [h']
  rfl

lemma even_neg_apply {B : Type*} [AddCommGroup B] (f : AddMonoid.End B)
    {n : ℕ} (h : Even n) (x : B) : ((-f)^n) x = (f^n) x := by
  have h' : (-f)^n = f^n := h.neg_pow f
  rw [h']

lemma even_symmetric (h : Odd p) (hm : Even m) (x y : L) :
    normalized e hs hp (halfStep p m) x y = normalized e hs hp (halfStep p m) y x := by
  have hsuc : Odd (m+1) := by obtain ⟨k,hk⟩ := hm; exact ⟨k,by omega⟩
  rw [normalized_apply,normalized_apply,transposition e hs hp,odd_neg_apply _ hsuc,
    double_shift h,map_neg,neg_neg,mul_apply,shift_pow_invariant]

lemma odd_skew (h : Odd p) (hm : Odd m) (x y : L) :
    normalized e hs hp (halfStep p m) x y = -normalized e hs hp (halfStep p m) y x := by
  have hsuc : Even (m+1) := by obtain ⟨k,hk⟩ := hm; exact ⟨k+1,by omega⟩
  rw [normalized_apply,normalized_apply,transposition e hs hp,even_neg_apply _ hsuc,double_shift h,
    mul_apply,shift_pow_invariant]

end Rotation
end TupleLevel
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.TupleLevel.form_project
#print axioms ECPoints.PadicChart.TupleLevel.normalized_left
#print axioms ECPoints.PadicChart.TupleLevel.normalized_right
#print axioms ECPoints.PadicChart.TupleLevel.even_symmetric
#print axioms ECPoints.PadicChart.TupleLevel.odd_skew
