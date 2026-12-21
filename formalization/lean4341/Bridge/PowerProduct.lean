import Bridge.PowerFactor
import Bridge.TupleAdjoint

/-!
# The radical and the value on an ordinary column

The product pairing on the core has block-constant tuples in its
radical. Moving T−1 across the pairing reduces the only radical
inclusion needed here to this block identity.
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

variable {Z : Type*} [AddCommGroup Z] (e : A →+ A →+ Z)


def prod (x y : M) : Z :=
  TupleLevel.product N e (ambient h x) (ambient h y)

lemma prod_sum (x y : M) : prod h e x y = ∑ i, e (x.val i) (y.val i) := rfl

lemma prod_sub_left (x y z : M) : prod h e (x-y) z = prod h e x z - prod h e y z := by
  rw [prod,prod,prod,map_sub,map_sub,AddMonoidHom.sub_apply]

lemma prod_sub_right (x y z : M) : prod h e x (y-z) = prod h e x y - prod h e x z := by
  rw [prod,prod,prod,map_sub,map_sub]

lemma prod_shift (x y : M) (i : Fin N) :
    prod h e (translate (kernel h) i x) (translate (kernel h) i y) = prod h e x y :=
  Equiv.sum_comp (Equiv.addRight i) (fun i => e (x.val i) (y.val i))

lemma prod_pi (x y : M) : prod h e (pi h x) y = -prod h e ((T) x) (pi h y) := by
  change prod h e ((T) x - x) y = -prod h e ((T) x) ((T) y - y)
  rw [prod_sub_left,prod_sub_right,prod_shift,neg_sub]

lemma prod_fixed (x y : M) (hy : (R) y = y) : prod h e x y = 0 := by
  have each (i : Fin q) (j : Fin p) : y.val (blockIndex h (i,j)) = y.val i.val := by
    have powers (r : ℕ) : ((R)^r) y = y := by
      induction r with
      | zero => rw [pow_zero]; rfl
      | succ r ih => rw [pow_succ']; exact (congrArg (R) ih).trans hy
    have t := powers j.val
    rw [← pow_mul,rot_pow] at t
    rw [block_apply,kernel_val]
    exact congrFun (congrArg Subtype.val t) i.val
  rw [prod_sum,← Equiv.sum_comp (blockIndex h) (fun i => e (x.val i) (y.val i)),Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  simp only [each]
  have z := congrArg e ((block_iff h x.val).mp x.property i)
  rw [map_sum,map_zero] at z
  let ev : (A →+ Z) →+ Z := AddMonoidHom.mk' (fun f => f (y.val i.val)) (fun _ _ => rfl)
  have t := congrArg ev z
  rw [map_sum,map_zero] at t
  exact t


lemma prod_pi_pow (m : ℕ) (x y : M)
    (hy : (R) ((pi h ^ m) y) = (pi h ^ m) y) :
    prod h e ((pi h ^ m) x) y = 0 := by
  induction m generalizing x y with
  | zero =>
    rw [pow_zero] at hy ⊢
    exact prod_fixed h e x y hy
  | succ m ih =>
    rw [pow_succ] at hy
    rw [pow_succ']
    have c : Commute (T) (pi h) := (Commute.refl _).sub_right (Commute.one_right _)
    change prod h e (pi h ((pi h ^ m) x)) y = _
    rw [prod_pi,show (T) ((pi h ^ m) x) = (pi h ^ m) ((T) x) from
      DFunLike.congr_fun (c.pow_right m).eq x,ih _ (pi h y) hy,neg_zero]

def pair (m : ℕ) (x y : M) : Z := prod h e x (D h m y)

theorem radical (m : ℕ) (x y : M) (hy : p^(m+1) • y = 0) :
    pair h e m ((pi h ^ m) x) y = 0 := by
  refine prod_pi_pow h e m x _ ?_
  have eq : (pi h ^ m) (D h m y) = D h m ((pi h ^ m) y) :=
    DFunLike.congr_fun ((pi_commute_D h m).pow_left m).eq _
  rw [eq]
  exact D_fixed h m _ ((H_pi h m y).trans hy)

lemma pair_sub (m : ℕ) (x y z : M) :
    pair h e m (x-y) z = pair h e m x z - pair h e m y z :=
  prod_sub_left h e _ _ _

lemma pair_shift (m : ℕ) (x y : M) (j : Fin N) :
    pair h e m (translate (kernel h) j x) (translate (kernel h) j y) =
      pair h e m x y := by
  have comm (z : M) : translate (kernel h) j ((T) z) =
      (T) (translate (kernel h) j z) := by
    apply Subtype.ext
    funext i
    simp only [translate_apply,add_right_comm i j 1]
  unfold pair
  refine (congrArg (prod h e _) (map_D h _ comm m y).symm).trans (prod_shift h e x _ j)


def col : A →+ (M) := (primitiveEquiv h A).toAddMonoidHom.comp (embed h)

lemma col_val (x : A) (i : Fin N) :
    (col h x).val i = spike x i - spike x (i + (q : Fin N)) := by
  change spike x i - (shift N A ^ q) (spike x) i = _
  rw [shift_apply]

lemma pair_col (m : ℕ) (x : A) (y : M) :
    pair h e m (col h x) y = e x ((H h m y).val 0) := by
  have read (z : M) (j : Fin N) :
      ∑ i : Fin N, e (spike x (i+j)) (z.val i) = e x (z.val (-j)) := by
    rw [Finset.sum_eq_single_of_mem (-j) (Finset.mem_univ _)]
    · simp [spike]
    · intro i _ ne
      simp [spike,show i+j ≠ 0 from fun h => ne (eq_neg_of_add_eq_zero_left h)]
  have cell : ∑ i : Fin N, e (spike x i) ((D h m y).val i) = e x ((D h m y).val 0) := by
    simpa only [add_zero,neg_zero] using read (D h m y) 0
  rw [pair,prod_sum]
  simp only [col_val,map_sub,AddMonoidHom.sub_apply,Finset.sum_sub_distrib,cell,read]
  rw [← map_sub,← D_shift]
  change e x _ = e x ((D h m y).val 0 - (D h m y).val (0 + -(q : Fin N)))
  rw [zero_add]

end ECPoints.Global.PrimitivePair

#print axioms ECPoints.Global.PrimitivePair.radical
#print axioms ECPoints.Global.PrimitivePair.pair_col
#print axioms ECPoints.Global.PrimitivePair.pair_shift
