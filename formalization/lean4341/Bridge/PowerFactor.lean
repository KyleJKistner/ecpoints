import Bridge.PowerBlocks

/-!
# The primitive isogeny, division factor and block correction

For E-valued relative tuples T is forward rotation and R = T^q.
The weight F satisfies (T−1)F=p. The block weight B satisfies
(R−1)B=p. The tensor pairing at level m uses D=R B F^m, so that
(1−R⁻¹)D=p F^m, exactly the factor needed for the ordinary column.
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

abbrev pi : AddMonoid.End (M) := (T) - 1
def F : AddMonoid.End (M) := weight p q (T)
def B : AddMonoid.End (M) := weight p 1 (R)
def H (m : ℕ) : AddMonoid.End (M) := (p : AddMonoid.End (M)) * F (A := A) h ^ m
def D (m : ℕ) : AddMonoid.End (M) := (R) * B h * F h ^ m

lemma rot_pow (m : ℕ) (x : M) : ((T)^m) x = translate (kernel h) (m : Fin N) x := by
  induction m with
  | zero => rw [pow_zero,Nat.cast_zero]; exact Subtype.ext (funext fun i => by
      change x.val i = x.val (i+0)
      rw [add_zero])
  | succ m ih =>
    rw [pow_succ']
    change (T) (((T)^m) x) = _
    rw [ih]
    apply Subtype.ext
    funext i
    rw [translate_apply,translate_apply,translate_apply,Nat.cast_succ,add_assoc,add_comm (1 : Fin N)]

lemma rel_zero : rel p q (T) = 0 := by
  apply AddMonoidHom.ext
  intro x
  change rel p q (T) x = 0
  have hx := translate_sum (kernel h) x
  rw [← Equiv.sum_comp (kernelIndex h) (fun b : kernel h => translate (kernel h) b.val x)] at hx
  erw [rel,geom,end_sum,Finset.sum_range]
  simpa only [← pow_mul,rot_pow,kernel_val] using hx

lemma pi_F : pi (A := A) h * F (A := A) h = p := by
  rw [pi,F,weight_left,rel_zero,sub_zero]

lemma F_pi : F (A := A) h * pi (A := A) h = p := by
  rw [pi,F,weight_right,rel_zero,sub_zero]

lemma R_B : ((R)-1)*B (A := A) h = p := by
  rw [B,weight_left]
  change _ - geom p ((R)^1) = _
  rw [pow_one,show geom p (R) = 0 from rel_zero h,sub_zero]

lemma commute_weight {X Y : AddMonoid.End (M)} (n : ℕ) (c : Commute X Y) :
    Commute X (weight p n Y) :=
  (Commute.sum_right _ _ _ (fun _ _ => Commute.sum_right _ _ _
    fun t _ => c.pow_right t)).neg_right

lemma pi_commute_F : Commute (pi (A := A) h) (F h) :=
  (pi_F h).trans (F_pi h).symm


lemma pi_commute_D (m : ℕ) : Commute (pi (A := A) h) (D h m) := by
  have c : Commute (pi (A := A) h) (R) :=
    (((Commute.refl (T)).sub_left (Commute.one_left (T))).pow_right q)
  exact (c.mul_right (commute_weight h 1 c)).mul_right ((pi_commute_F h).pow_right m)

lemma H_val (m : ℕ) (x : M) : H h m x = p • (F h ^ m) x := by
  change (p : AddMonoid.End (M)) ((F h ^ m) x) = _
  rw [AddMonoid.End.natCast_apply]

lemma pi_F_pow (m : ℕ) (x : M) : (pi h ^ m) ((F h ^ m) x) = p^m • x := by
  change (pi h ^ m * F h ^ m : AddMonoid.End (M)) x = _
  rw [← (pi_commute_F h).mul_pow,pi_F,← Nat.cast_pow,AddMonoid.End.natCast_apply]

lemma pi_H (m : ℕ) (x : M) : (pi h ^ m) (H h m x) = p^(m+1) • x := by
  rw [H_val,map_nsmul,pi_F_pow,pow_succ',mul_smul]

lemma H_pi (m : ℕ) (x : M) : H h m ((pi h ^ m) x) = p^(m+1) • x := by
  rw [H_val,pow_succ',mul_smul,← pi_F_pow h m]
  exact congrArg (fun z => p • z) (DFunLike.congr_fun ((pi_commute_F h).symm.pow_pow m m).eq x)

lemma D_val (m : ℕ) (x : M) :
    D h m x = (R) (B h ((F h ^ m) x)) := rfl

lemma D_diff (m : ℕ) (x : M) : D h m x - B h ((F h ^ m) x) = H h m x := by
  change (((R) - 1) * B (A := A) h) ((F h ^ m) x) = _
  rw [R_B]
  rfl

lemma D_shift (m : ℕ) (x : M) :
    D h m x - translate (kernel h) (-(q : Fin N)) (D h m x) = H h m x := by
  have eq : translate (kernel h) (-(q : Fin N)) (D h m x) = B h ((F h ^ m) x) := by
    rw [D_val,rot_pow]
    apply Subtype.ext
    funext i
    rw [translate_apply,translate_apply,add_assoc,neg_add_cancel,add_zero]
  rw [eq,D_diff]

lemma D_fixed (m : ℕ) (x : M) (hx : H h m x = 0) :
    (R) (D h m x) = D h m x := by
  exact congrArg (R) (sub_eq_zero.mp ((D_diff h m x).trans hx))


variable {Z : Type} [AddCommGroup Z]
  (f : Tuples (kernel h) A →+ Tuples (kernel h) Z)
  (c : ∀ x, f (translate (kernel h) 1 x) = translate (kernel h) 1 (f x))

include c in
lemma map_rot (n : ℕ) (x : M) :
    f (((T) ^ n) x) = ((translate (kernel h) 1 ^ n) (f x)) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact (c _).trans (congrArg (translate (kernel h) 1) ih)

include c in
lemma map_weight (u v : ℕ) (x : M) :
    f (weight p u ((T)^v) x) = weight p u (translate (kernel h) 1 ^ v) (f x) := by
  unfold weight geom
  simp only [end_neg,end_sum,map_neg,map_sum,← pow_mul,map_rot h f c]

include c in
lemma map_F (x : M) : f (F h x) = F h (f x) := by
  simpa only [pow_one,F] using map_weight h f c q 1 x

include c in
lemma map_F_pow (m : ℕ) (x : M) : f ((F h ^ m) x) = (F h ^ m) (f x) := by
  induction m with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ',pow_succ']
    exact (map_F h f c _).trans (congrArg (F h) ih)

include c in
lemma map_H (m : ℕ) (x : M) : f (H h m x) = H h m (f x) := by
  rw [H_val,H_val,map_nsmul,map_F_pow h f c]

include c in
lemma map_D (m : ℕ) (x : M) : f (D h m x) = D h m (f x) := by
  rw [D_val,D_val,map_rot h f c]
  unfold B
  rw [map_weight h f c,map_F_pow h f c]

end ECPoints.Global.PrimitivePair

#print axioms ECPoints.Global.PrimitivePair.D_shift
#print axioms ECPoints.Global.PrimitivePair.map_D
#print axioms ECPoints.Global.PrimitivePair.pi_H
#print axioms ECPoints.Global.PrimitivePair.H_pi
