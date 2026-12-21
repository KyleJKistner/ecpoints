import Bridge.TupleMoment
/-!
# A simultaneous division operator on augmentation tuples

For R the cyclic shift and π = R−1, F = ∑ i R^i weighted by i
satisfies π F = F π = p. At arbitrary level m set N = p^(m+1),
D = F^(m+1) and H = π D. Then π^m H = H π^m = N. This gives a
surjection from the N-torsion tuples onto the π^m-torsion when
multiplication by p is surjective.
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

variable (p A) in
def factor : AddMonoid.End M :=
  AddMonoidHom.mk' (fun x => ∑ i : Fin p, i.val • (R ^ i.val) x)
    (fun x y => by simp only [map_add,smul_add,Finset.sum_add_distrib])

variable (p A) in
abbrev pi : AddMonoid.End M := R - 1

variable (p A) in
def D (m : ℕ) : AddMonoid.End M := factor p A ^ (m+1)

variable (p A) in
def H (m : ℕ) : AddMonoid.End M := pi p A * D p A m

def period (p m : ℕ) := p ^ (m+1)

lemma mul_apply {U : Type*} [AddCommGroup U] (a b : AddMonoid.End U) (x : U) :
    (a * b) x = a (b x) := rfl

lemma factor_apply (x : M) :
    factor p A x = ∑ i : Fin p, i.val • (R ^ i.val) x := rfl

lemma ext_factor (x : M) (i : Fin p) :
    (factor p A x).val i = ∑ j : Fin p, j.val • x.val (i+j) := by
  let e : M →+ A := AddMonoidHom.mk' (fun y => y.val i) (fun _ _ => rfl)
  change e (factor p A x) = _
  rw [factor_apply,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_nsmul]
  change _ • ((R ^ j.val) x).val i = _
  rw [rotate_pow_apply,Fin.cast_val_eq_self]

lemma pi_apply (x : M) (i : Fin p) : (pi p A x).val i = x.val (i+1)-x.val i := rfl

lemma factor_pi : factor p A * pi p A = p := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  funext i
  erw [mul_apply,ext_factor,AddMonoid.End.natCast_apply]
  let t : M := ⟨fun j => x.val (i+j),(Equiv.sum_comp (Equiv.addLeft i) x.val).trans x.property⟩
  have ht : t.val 0 = x.val i := by change x.val (i+0) = _; rw [add_zero]
  have e := Twist.telescope t
  rw [ht] at e
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) e
  rw [pi_apply]
  change _ • (_ - _) = _ • (x.val (i+(j+1)) - _)
  rw [add_assoc]


section Naturality
variable {A' : Type*} [AddCommGroup A'] (u : Tuples p A →+ Tuples p A')
  (h : ∀ x : Tuples p A, u (rotate p A x) = rotate p A' (u x))

omit [NeZero p] in
lemma pow_map {a : AddMonoid.End M} {b : AddMonoid.End (Tuples p A')}
    (comm : ∀ x : M, u (a x) = b (u x)) (n : ℕ) (x : M) :
    u ((a ^ n) x) = (b ^ n) (u x) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply,mul_apply,comm,ih]

include h

lemma map_factor (x : M) : u (factor p A x) = factor p A' (u x) := by
  rw [factor_apply,factor_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (map_nsmul u _ _).trans (congrArg (i.val • ·) (pow_map u h _ _))

lemma map_pi (x : M) : u (pi p A x) = pi p A' (u x) := by
  change u (R x - x) = rotate p A' (u x) - u x
  rw [map_sub,h]

lemma map_D (m : ℕ) (x : M) : u (D p A m x) = D p A' m (u x) :=
  pow_map u (map_factor u h) _ _

lemma map_H (m : ℕ) (x : M) : u (H p A m x) = H p A' m (u x) :=
  (map_pi u h _).trans (congrArg (pi p A') (map_D u h m x))

end Naturality

lemma comm_factor : Commute (pi p A) (factor p A) := by
  apply AddMonoidHom.ext
  intro x
  exact map_factor (pi p A) (fun y => (map_pi R (fun _ => rfl) y).symm) x

lemma pi_factor : pi p A * factor p A = p := comm_factor.eq.trans factor_pi

lemma power_H (m : ℕ) : pi p A ^ m * H p A m = ↑(period p m) := by
  rw [H,D,← mul_assoc,← pow_succ,← comm_factor.mul_pow,pi_factor,period,Nat.cast_pow]

lemma H_power (m : ℕ) : H p A m * pi p A ^ m = ↑(period p m) := by
  have hc : Commute (pi p A) (H p A m) :=
    (Commute.refl _).mul_right (comm_factor.pow_right _)
  rw [← (hc.pow_left m).eq,power_H]

lemma H_onto (hp : Function.Surjective (fun x : M => p • x)) (m : ℕ) :
    Function.Surjective (H p A m) := by
  intro x
  have div (n : ℕ) : ∀ z : M, ∃ y, (p^n : ℕ) • y = z := by
    induction n with
    | zero => exact fun z => ⟨z,by rw [pow_zero,one_smul]⟩
    | succ n ih =>
      intro z
      obtain ⟨t,ht⟩ := hp z
      obtain ⟨y,hy⟩ := ih t
      exact ⟨y,by rw [pow_succ,mul_nsmul,hy]; exact ht⟩
  obtain ⟨y,hy⟩ := div (m+1) x
  exact ⟨(pi p A ^ m) y,by rw [← mul_apply,H_power,AddMonoid.End.natCast_apply]; exact hy⟩

variable (A) in
abbrev tor (n : ℕ) := (n : AddMonoid.End A).ker

variable (p A) in
abbrev level (m : ℕ) := (pi p A ^ m).ker

variable (p A) in
abbrev source (m : ℕ) := Tuples p (tor A (period p m))

section Lift
variable {m : ℕ}

lemma killed {n : ℕ} (x : tor A n) : n • x.val = 0 := by
  rw [← AddMonoid.End.natCast_apply]
  exact x.property

def up : source p A m →+ M :=
  AddMonoidHom.mk' (fun t => ⟨fun i => (t.val i).val,by
    let inc := (tor A (period p m)).subtype
    change ∑ i, inc (t.val i) = 0
    rw [← map_sum,show ∑ i, t.val i = 0 from t.property,map_zero]⟩) (fun _ _ => rfl)

lemma up_rot (x : source p A m) :
    up (rotate _ _ x) = R (up x) := rfl

omit [NeZero p] in
lemma up_inj : Function.Injective (up (p := p) (A := A) (m := m)) := by
  intro x y h
  exact Subtype.ext (funext fun i => Subtype.ext (congrFun (congrArg Subtype.val h) i))

omit [NeZero p] in
lemma up_killed (x : source p A m) : period p m • up x = 0 :=
  Subtype.ext (funext fun i => killed (x.val i))

omit [NeZero p] in
lemma up_image {x : M} (hx : period p m • x = 0) : ∃ t : source p A m, up t = x := by
  let y : Fin p → tor A (period p m) := fun i => ⟨x.val i, by
    apply AddMonoidHom.mem_ker.mpr
    erw [AddMonoid.End.natCast_apply]
    exact congrFun (congrArg Subtype.val hx) i⟩
  have hz : ∑ i, y i = 0 := by
    apply (tor A (period p m)).subtype_injective
    rw [map_sum,map_zero]
    exact x.property
  exact ⟨⟨y,hz⟩,rfl⟩

lemma H_killed (x : M) : (pi p A ^ m) (H p A m x) = period p m • x := by
  rw [← mul_apply,power_H,AddMonoid.End.natCast_apply]

def project : source p A m →+ level p A m :=
  AddMonoidHom.mk' (fun x => ⟨H p A m (up x),AddMonoidHom.mem_ker.mpr
    ((H_killed _).trans (up_killed x))⟩) (fun x y =>
      Subtype.ext (map_add (H p A m) (up x) (up y)))

lemma project_val (x : source p A m) : (project x).val = H p A m (up x) := rfl

lemma project_eq_zero (x : source p A m) :
    project x = 0 ↔ H p (tor A (period p m)) m x = 0 := by
  rw [← Subtype.val_inj,project_val,← map_H up up_rot,← up_inj.eq_iff (a := H _ _ _ x) (b := 0)]
  rw [map_zero]
  rfl

lemma project_surjective (hp : Function.Surjective (fun x : M => p • x)) :
    Function.Surjective (project (p := p) (A := A) (m := m)) := by
  intro y
  obtain ⟨x,hx⟩ := H_onto hp m y.val
  have h : period p m • x = 0 := by rw [← H_killed,hx]; exact y.property
  obtain ⟨t,ht⟩ := up_image h
  exact ⟨t,Subtype.ext (by rw [project_val,ht,hx])⟩

end Lift
end TupleLevel
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.TupleLevel.power_H
#print axioms ECPoints.PadicChart.TupleLevel.project_surjective
