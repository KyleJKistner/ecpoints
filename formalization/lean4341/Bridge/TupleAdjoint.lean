import Bridge.TupleDivision
/-!
# Cyclic adjunction and radical calculations

On zero-sum tuples the sum of a nondegenerate pairing on A has
radical the diagonal. For the cyclic operator F we have F† = −R F.
Consequently (X,Y) ↦ ⟨X,D Y⟩ has radical precisely ker H on both
sides, without any assumption that the coefficients are a field.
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

variable (e : A →+ A →+ C)
variable (p) in
def product : M →+ M →+ C :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => ∑ i, e (x.val i) (y.val i))
    (fun y z => by
      change ∑ i, e (x.val i) (y.val i + z.val i) = _
      simp only [map_add,Finset.sum_add_distrib]))
    (fun x y => AddMonoidHom.ext fun z => by
      change ∑ i, e (x.val i + y.val i) (z.val i) =
        (∑ i, e (x.val i) (z.val i)) + (∑ i, e (y.val i) (z.val i))
      simp only [map_add,AddMonoidHom.add_apply,Finset.sum_add_distrib])

omit [NeZero p] in
lemma product_apply (x y : M) : product p e x y = ∑ i, e (x.val i) (y.val i) := rfl

omit [NeZero p] in
lemma product_swap (hs : ∀ x y, e x y = -e y x) (x y : M) :
    product p e x y = -product p e y x := by
  rw [product_apply,product_apply,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => hs _ _

lemma product_shift (x y : M) (n : ℕ) :
    product p e ((R ^ n) x) ((R ^ n) y) = product p e x y := by
  simp only [product_apply,rotate_pow_apply]
  exact Equiv.sum_comp (Equiv.addRight (n : Fin p)) (fun i => e (x.val i) (y.val i))

lemma product_inverse (x y : M) (j : Fin p) :
    product p e ((R ^ j.val) x) y = product p e x ((R ^ (-j).val) y) := by
  refine Eq.trans ?_ (product_shift e x ((R ^ (-j).val) y) j.val)
  have h : (R ^ j.val) ((R ^ (-j).val) y) = y := by
    apply Subtype.ext
    funext i
    simp only [rotate_pow_apply,Fin.cast_val_eq_self,add_neg_cancel_right]
  rw [h]

lemma product_radical (y : M) (hy : pi p A y = 0) (x : M) : product p e x y = 0 := by
  have hr : R y = y := sub_eq_zero.mp hy
  have hpow (n : ℕ) : (R ^ n) y = y := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [pow_succ',mul_apply,ih,hr]
  have hc (i : Fin p) : y.val i = y.val 0 := by
    have hh := congrFun (congrArg Subtype.val (hpow i.val)) 0
    simpa only [rotate_pow_apply,Fin.cast_val_eq_self,zero_add] using hh
  rw [product_apply]
  refine (Finset.sum_congr (g := fun i => e.flip (y.val 0) (x.val i)) rfl
    (fun i _ => congrArg (e (x.val i)) (hc i))).trans ?_
  rw [← map_sum,show ∑ i, x.val i = 0 from x.property,map_zero]

lemma product_detect (hn : ∀ y, (∀ x, e x y = 0) → y = 0)
    (y : M) (hy : ∀ x, product p e x y = 0) : pi p A y = 0 := by
  apply Subtype.ext
  funext i
  change (pi p A y).val i = 0
  apply hn
  intro x
  let f (j k : Fin p) := if k = j then x else (0 : A)
  have z : ∑ k, (f (i+1) k - f i k) = 0 := by simp [f,Finset.sum_sub_distrib]
  let t : M := ⟨fun k => f (i+1) k - f i k,z⟩
  have hl (j : Fin p) : ∑ k, e (f j k) (y.val k) = e x (y.val j) := by
    rw [Finset.sum_eq_single j]
    · simp only [f,ite_true]
    · exact fun k _ h => by simp [f,h]
    · simp
  have h := hy t
  change ∑ k, e (f (i+1) k - f i k) (y.val k) = 0 at h
  simp only [map_sub,AddMonoidHom.sub_apply,Finset.sum_sub_distrib,hl] at h
  rw [pi_apply,map_sub]
  exact h

omit [NeZero p] in
lemma sum_cancel {u v : Type*} [AddCommGroup v] [Fintype u] (f : u → v) (a : u)
    (g : u → ℕ) (h : u → ℕ) (n : ℕ) (ha : g a+h a = 0)
    (hg : ∀ i, i ≠ a → g i+h i = n) (hz : ∑ i, f i = 0) :
    (∑ i, g i • f i) + (∑ i, h i • f i) + n • f a = 0 := by
  classical
  rw [← Finset.sum_add_distrib,← Finset.sum_ite_eq' Finset.univ a (fun i => n • f i) |>.trans
    (ite_eq_left (Finset.mem_univ _)),← Finset.sum_add_distrib]
  have eq (i : u) : g i • f i + h i • f i + (if i = a then n • f i else 0) = n • f i := by
    rw [← add_smul]
    by_cases hr : i = a
    · subst i; rw [ha,zero_smul,zero_add,ite_eq_left rfl]
    · rw [hg _ hr,ite_eq_right hr,add_zero]
  simp only [eq,← Finset.smul_sum,hz,smul_zero]

lemma cyclic_sum (f : Fin p → C) (hf : ∑ i, f i = 0) :
    (∑ i, i.val • f (-i)) + (∑ i, i.val • f i) + p • f 0 = 0 := by
  have h : (∑ i : Fin p, (-i).val • f i) = ∑ i : Fin p, i.val • f (-i) := by
    simpa only [Equiv.neg_apply,neg_neg] using
      Equiv.sum_comp (Equiv.neg (Fin p)) (fun i => i.val • f (-i))
  rw [← h]
  apply sum_cancel f (0 : Fin p) (fun i => (-i).val) Fin.val p _ _ hf
  · simp
  · intro i hi
    rw [Fin.val_neg,ite_eq_right hi,Nat.sub_add_cancel i.isLt.le]

lemma sum_zero (y : M) : (∑ i : Fin p, (R ^ i.val) y) = 0 := by
  have hr := rotate_sum p A
  rw [Finset.sum_range] at hr
  let t : AddMonoid.End M →+ M := AddMonoidHom.mk' (fun u => u y) (fun _ _ => rfl)
  exact (map_sum t _ _).symm.trans (by rw [hr,map_zero])

lemma factor_adjoint (x y : M) :
    product p e (factor p A x) y = -product p e x (R (factor p A y)) := by
  let f (i : Fin p) := product p e x ((R ^ i.val) y)
  have hf : ∑ i, f i = 0 := by unfold f; rw [← map_sum,sum_zero,map_zero]
  have z : f 0 = product p e x y := by unfold f; rw [Fin.val_zero,pow_zero]; rfl
  have h : (product p e) (factor p A x) y = ∑ i, i.val • f (-i) := by
    change (product p e).flip y (factor p A x) = _
    rw [factor_apply,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_nsmul]
    exact congrArg (i.val • ·) (product_inverse e x y i)
  have h' : (product p e) x (factor p A y) = ∑ i, i.val • f i := by
    rw [factor_apply,map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_nsmul _ _ _
  have hr : R (factor p A y) = factor p A y + p • y := by
    have hs : R (factor p A y) - factor p A y = p • y := by
      change (pi p A * factor p A) y = _
      rw [pi_factor,AddMonoid.End.natCast_apply]
    exact (sub_eq_iff_eq_add'.mp hs)
  rw [hr,map_add,map_nsmul,h,h',← z]
  exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact cyclic_sum f hf)


lemma conjugate : Commute (-R) (factor p A) := by
  have h : Commute R (factor p A) := by
    apply AddMonoidHom.ext
    exact map_factor R (fun _ => rfl)
  exact h.neg_left

lemma factor_power_adjoint (x y : M) (n : ℕ) :
    product p e ((factor p A ^ n) x) y =
      product p e x ((factor p A ^ n) (((-R) ^ n) y)) := by
  induction n generalizing y with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',mul_apply,factor_adjoint,← map_neg,ih]
    change product p e x ((factor p A ^ n) (((-R)^n) ((-R) (factor p A y)))) = _
    rw [← mul_apply ((-R)^n) (-R),← pow_succ,← mul_apply ((-R)^(n+1)) (factor p A),
      (conjugate.pow_left (n+1)).eq,mul_apply,← mul_apply (factor p A ^ n) (factor p A),
      ← pow_succ,pow_succ' (factor p A) n]

variable (p) in
def raw (m : ℕ) : M →+ M →+ C :=
  AddMonoidHom.mk' (fun x => (product p e x).comp (D p A m))
    (fun x y => by ext z; rw [map_add]; rfl)

lemma raw_apply (m : ℕ) (x y : M) :
    raw p e m x y = product p e x (D p A m y) := rfl

lemma raw_swap (hs : ∀ x y, e x y = -e y x) (m : ℕ) (x y : M) :
    raw p e m x y = -raw p e m y (((-R) ^ (m+1)) x) := by
  rw [raw_apply,raw_apply,product_swap e hs,D,factor_power_adjoint]

lemma raw_shift (m : ℕ) (x y : M) : raw p e m (R x) (R y) = raw p e m x y := by
  erw [raw_apply,raw_apply,← map_D R (fun _ => rfl)]
  have h := product_shift e x (D p A m y) 1
  rw [pow_one] at h
  exact h

lemma raw_ker (m : ℕ) (y : M) (hy : H p A m y = 0) (x : M) :
    raw p e m x y = 0 := product_radical e (D p A m y) hy x

lemma raw_detect (hn : ∀ y, (∀ x, e x y = 0) → y = 0)
    (m : ℕ) (y : M) (hy : ∀ x, raw p e m x y = 0) : H p A m y = 0 :=
  product_detect e hn (D p A m y) hy

lemma raw_ker_left (hs : ∀ x y, e x y = -e y x) (m : ℕ) (x : M)
    (hx : H p A m x = 0) (y : M) : raw p e m x y = 0 := by
  have hR (z : M) : R ((-R) z) = (-R) (R z) := by
    exact map_neg R (R z)
  have h : H p A m (((-R) ^ (m+1)) x) = 0 := by
    have hc : ∀ z : M, (-R) (H p A m z) = H p A m ((-R) z) :=
      map_H (-R) (fun z => (hR z).symm) m
    erw [pow_map (H p A m) (fun z => (hc z).symm),hx,map_zero]
  rw [raw_swap e hs,raw_ker e m _ h,neg_zero]

lemma raw_detect_left (hs : ∀ x y, e x y = -e y x)
    (hn : ∀ y, (∀ x, e x y = 0) → y = 0) (m : ℕ) (x : M)
    (hx : ∀ y, raw p e m x y = 0) : H p A m x = 0 := by
  apply raw_detect e hn m x
  intro y
  rw [raw_swap e hs,hx,neg_zero]

end TupleLevel
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.TupleLevel.factor_power_adjoint
#print axioms ECPoints.PadicChart.TupleLevel.raw_detect_left
#print axioms ECPoints.PadicChart.TupleLevel.raw_ker_left
