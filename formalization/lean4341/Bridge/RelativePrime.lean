import Bridge.RelativePrimitive
import Bridge.RelativeTransport
import Bridge.RelativeSelmer
import Bridge.ProcyclicAbsoluteSel

/-!
# Order p as the first primitive layer

At a = 0, the relative subgroup is the entire index group. The
sum-zero and primitive tuples agree, preserving every geometric
coefficient map, the signed action, and forward rotation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6200

namespace ECPoints.RelativeTwist.Prime
open Function Selmer
open Selmer.SwitchRing.Frame
open scoped Fin.CommRing Classical

variable (p : Nat.Primes)
local notation "D" => Fin (p.val ^ (0+1))
local notation "B" => kernel (pow_succ p.val 0)

def castEquiv {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) : Fin n ≃+ Fin m := by
  subst m
  exact AddEquiv.refl _

theorem cast_one {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) :
    castEquiv h 1 = 1 := by
  subst m
  rfl

abbrev collapse : (D) ≃+ Fin p.val := castEquiv (pow_one p.val)

def index : (B) ≃ (D) where
  toFun i := i.val
  invFun i := ⟨i,(kernel_iff _ i).mpr (by rw [pow_zero]; exact one_dvd _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def raise {G : Type} [Group G] (χ : Additive G →+ Fin p.val) : Additive G →+ D :=
  (collapse p).symm.toAddMonoidHom.comp χ

theorem collapse_raise {G : Type} [Group G] (χ : Additive G →+ Fin p.val) (g : G) :
    collapse p (raise p χ (.ofMul g)) = χ (.ofMul g) := (collapse p).apply_symm_apply _

variable (A : Type) [AddCommGroup A]

def reindex : (Fin p.val → A) ≃+ ((D) → A) where
  toFun x i := x (collapse p i)
  invFun y i := y ((collapse p).symm i)
  left_inv x := funext fun i => congrArg x ((collapse p).apply_symm_apply i)
  right_inv y := funext fun i => congrArg y ((collapse p).symm_apply_apply i)
  map_add' _ _ := rfl

theorem trace_reindex (x : Fin p.val → A) (i : D) :
    trace (B) (reindex p A x) i = ∑ j, x j :=
  Equiv.sum_comp (((index p).trans (Equiv.addLeft i)).trans (collapse p).toEquiv) x

theorem zero_iff (x : Fin p.val → A) :
    x ∈ Arithmetic.normZero p.val A ↔ reindex p A x ∈ normZero (B) A := by
  change (∑ j, x j) = 0 ↔ ∀ i : D, trace (B) (reindex p A x) i = 0
  simp only [trace_reindex,forall_const]

def tuple : Arithmetic.Tuples p.val A ≃+ Tuples (B) A :=
  Transport.subgroup (reindex p A) _ _ (zero_iff p A)

theorem tuple_apply (x : Arithmetic.Tuples p.val A) (i : D) :
    (tuple p A x).val i = x.val (collapse p i) := rfl

theorem tuple_rotate (x : Arithmetic.Tuples p.val A) :
    tuple p A (Arithmetic.rotate p.val A x) = translate (B) 1 (tuple p A x) := by
  apply Subtype.ext
  funext i
  rw [tuple_apply,Arithmetic.rotate_apply,translate_apply,tuple_apply,map_add]
  exact congrArg (fun z => x.val (collapse p i + z)) (cast_one _).symm


open ECPoints.PadicChart

theorem tuple_action {G : Type} [Group G] (u : G →* AddMonoid.End A)
    (χ : Additive G →+ Fin p.val) (g : G) (x : Arithmetic.Tuples p.val A) :
    tuple p A (Twist.action u χ g x) = action (B) u (raise p χ) g (tuple p A x) := by
  apply Subtype.ext
  funext i
  rw [tuple_apply,Twist.action_apply,action_apply,tuple_apply,map_sub,collapse_raise]

open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Global.NorthBridge.Signed ECPoints.PadicChart Selmer.KummerPreimage
variable (E : WeierstrassCurve ℚ) (χ : Additive GQ →+ Fin p.val)
local notation "β" => raise p χ

def primary : absolutePrimary E p ≃+ torsion (B) E p :=
  Transport.subgroup (tuple p (Tate.Geom E)) _ _ (fun x => by
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨n,by rw [← map_nsmul,hn,map_zero]⟩
    · rintro ⟨n,hn⟩
      exact ⟨n,(tuple p (Tate.Geom E)).injective (by rw [map_nsmul,hn,map_zero])⟩)

theorem primary_val (x : absolutePrimary E p) :
    (primary p E x).val = tuple p (Tate.Geom E) x.val := rfl


theorem principal_iff (q : Nat.Primes) (f : GLoc q → absolutePrimary E p) :
    Principal (Twist.localU E p q (absoluteChar p χ q)) (fun g => absoluteLocal E p q (f g).val) ↔
    Principal (RelativeTwist.localAction (B) E (β) q)
      (fun g => atPlace (B) E q (primary p E (f g)).val) := by
  let e := tuple p (Curve.localGeom E q)
  let L := Twist.localU E p q (absoluteChar p χ q)
  let M := RelativeTwist.localAction (B) E (β) q
  have law (g : GLoc q) (x : Arithmetic.Tuples p.val (Curve.localGeom E q)) :
      e (L g x) = M g (e x) :=
    tuple_action p _ (Curve.localAction E q) (absoluteChar p χ q) g x
  have deltaeq (g : GLoc q) (y : Arithmetic.Tuples p.val (Curve.localGeom E q)) :
      e (delta L y g) = delta M (e y) g := by rw [delta,map_sub,law,delta]
  have comm (g : GLoc q) :
      e (absoluteLocal E p q (f g).val) = atPlace (B) E q (primary p E (f g)).val := rfl
  constructor
  · rintro ⟨y,h⟩
    exact ⟨e y,funext fun g =>
      (deltaeq g y).symm.trans ((congrArg e (congrFun h g)).trans (comm g))⟩
  · rintro ⟨z,h⟩
    obtain ⟨y,rfl⟩ := e.surjective z
    exact ⟨y,funext fun g =>
      e.injective ((deltaeq g y).trans ((congrFun h g).trans (comm g).symm))⟩

end ECPoints.RelativeTwist.Prime

#print axioms ECPoints.RelativeTwist.Prime.tuple_action
#print axioms ECPoints.RelativeTwist.Prime.principal_iff
