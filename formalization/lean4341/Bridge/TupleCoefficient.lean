import Bridge.TupleCharacterDescent

/-!
# The archive's finite cyclotomic ring acts on the actual kernel

Quotient the action of the geometric order using GeoOrder's
approximation and reflection lemmas. The completed ring need never
act on the full geometric point group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
namespace ECPoints.PadicChart
open Filter Topology

set_option synthInstance.maxHeartbeats 180000
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Selmer.SwitchRing.Frame Arithmetic KummerPreimage Primitive
open Selmer.ResidualRows Selmer.Bar Selmer.ContinuousFibre Selmer.FibreSubgroup
open ECPoints.Curve ECPoints.Local.Unramified
open scoped Fin.NatCast ECPoints.Tate

open OAI.NumberTheory.Transcendence Modularity Arith Arith.LocalCoh
open ArithDual ArithDual.Audit
open scoped Fin.CommRing

open Module
namespace TupleLevel
namespace Coeff
variable {J : Type} [CommRing J] [StarRing J] {p : Nat.Primes}
  (C : Cyclo.Data J (ZMod p.val) p.val) (m : ℕ) (A : Type) [AddCommGroup A]
local notation "M" => Tuples p.val A
local notation "L" => level p.val A m

def projection : C.order →+* C.R m := (C.fJ m).comp C.order.subtype

lemma surjective : Function.Surjective (projection C m) := by
  intro x
  obtain ⟨r,rfl⟩ := C.onto m x
  obtain ⟨s,hs⟩ := (C.integralOrder p.property (Nat.card_zmod _)).approximate m r
  exact ⟨s,((C.eq m _ _).mpr hs).symm⟩

lemma reflect (s : C.order) (h : projection C m s = 0) : C.uniformInOrder ^ m ∣ s :=
  (C.integralOrder p.property (Nat.card_zmod _)).reflect m s ((C.ker m _).mp h)

lemma pi_pow (x : M) :
    letI := tupleModule C p.property A
    (TupleLevel.pi p.val A ^ m) x = C.uniformInOrder ^ m • x := by
  let := tupleModule C p.property A
  induction m with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ m ih =>
    rw [pow_succ',mul_apply,pow_succ',mul_smul,pi_scalar C p.property,ih]

lemma kill (x : L) :
    letI := tupleModule C p.property A
    C.uniformInOrder ^ m • x.val = 0 := (pi_pow C m A x.val).symm.trans x.property

def orderAction : C.order →+* AddMonoid.End L :=
  letI := tupleModule C p.property A
  { toFun := fun s => AddMonoidHom.mk' (fun x => ⟨s • x.val,AddMonoidHom.mem_ker.mpr (by
      erw [pi_pow C m A,smul_comm,kill C m A x,smul_zero])⟩)
      (fun x y => Subtype.ext (smul_add s x.val y.val))
    map_zero' := AddMonoidHom.ext fun x => Subtype.ext (zero_smul _ x.val)
    map_one' := AddMonoidHom.ext fun x => Subtype.ext (one_smul _ x.val)
    map_add' := fun s t => AddMonoidHom.ext fun x => Subtype.ext (add_smul s t x.val)
    map_mul' := fun s t => AddMonoidHom.ext fun x => Subtype.ext (mul_smul s t x.val) }

lemma order_val (s : C.order) (x : L) :
    letI := tupleModule C p.property A
    (orderAction C m A s x).val = s • x.val := rfl

lemma wellDefined : RingHom.ker (projection C m) ≤ RingHom.ker (orderAction C m A) := by
  let := tupleModule C p.property A
  intro s hs
  obtain ⟨t,ht⟩ := reflect C m s hs
  apply RingHom.mem_ker.mpr
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change s • x.val = (0 : M)
  rw [ht,mul_smul,smul_comm,kill C m A,smul_zero]

def action : C.R m →+* AddMonoid.End L :=
  (projection C m).liftOfSurjective (surjective C m) ⟨orderAction C m A,wellDefined C m A⟩

lemma action_repr (s : C.order) : action C m A (projection C m s) = orderAction C m A s := by
  simp only [action,RingHom.liftOfSurjective,RingHom.liftOfRightInverse_comp_apply]

lemma apply_repr (s : C.order) (x : L) :
    letI := tupleModule C p.property A
    (action C m A (projection C m s) x).val = s • x.val := by
  rw [action_repr]
  rfl

lemma root_action : action C m A (C.fJ m C.u) = shift p.val A m := by
  change action C m A (projection C m C.rootInOrder) = _
  rw [action_repr]
  apply AddMonoidHom.ext
  intro x
  exact Subtype.ext (tuple_root C p.property A x.val)

lemma uniform_action (x : L) :
    (action C m A (C.fJ m C.π) x).val = TupleLevel.pi p.val A x.val := by
  change (action C m A (projection C m C.uniformInOrder) x).val = _
  rw [action_repr]
  exact (pi_scalar C p.property x.val).symm

lemma uniform_pow (n : ℕ) (x : L) :
    (action C m A ((C.fJ m C.π)^n) x).val = (TupleLevel.pi p.val A ^ n) x.val := by
  induction n with
  | zero => rw [pow_zero,pow_zero,map_one]; rfl
  | succ n ih => rw [pow_succ',map_mul,mul_apply,uniform_action,ih,pow_succ',mul_apply]

lemma induction (P : C.R m → Prop) (root : P (C.fJ m C.u)) (zero : P 0) (one : P 1)
    (add : ∀ s t, P s → P t → P (s+t)) (neg : ∀ s, P s → P (-s))
    (mul : ∀ s t, P s → P t → P (s*t)) (a : C.R m) : P a := by
  obtain ⟨⟨s,hs⟩,rfl⟩ := surjective C m a
  change P (C.fJ m s)
  change s ∈ Subring.closure {C.u} at hs
  induction hs using Subring.closure_induction with
  | mem s hs => obtain rfl := Set.mem_singleton_iff.mp hs; exact root
  | zero => rw [map_zero]; exact zero
  | one => rw [map_one]; exact one
  | add s t _ _ ih1 ih2 => rw [map_add]; exact add _ _ ih1 ih2
  | neg s _ ih => rw [map_neg]; exact neg _ ih
  | mul s t _ _ ih1 ih2 => rw [map_mul]; exact mul _ _ ih1 ih2

lemma commute (u : AddMonoid.End M) (hu : ∀ x, u (rotate p.val A x) = rotate p.val A (u x))
    (s : C.order) (x : M) :
    letI := tupleModule C p.property A
    u (s • x) = s • u x := by
  let := tupleModule C p.property A
  exact C.commute_order u (fun y => by rw [tuple_root C p.property,tuple_root C p.property,hu]) s x

lemma balance {D : Type*} [AddCommGroup D] (b : L →+ L →+ D)
    (h : ∀ x y, b (shift p.val A m x) (shift p.val A m y) = b x y)
    (s : C.R m) (x y : L) :
    b (action C m A s x) y = b x (action C m A (star s) y) := by
  revert x y
  refine induction C m
    (fun t => ∀ x y, b (action C m A t x) y = b x (action C m A (star t) y))
    ?_ ?_ ?_ ?_ ?_ ?_ s
  · intro x y
    refine Eq.trans ?_ (h x (action C m A (star (C.fJ m C.u)) y))
    rw [← root_action C,← mul_apply,← map_mul,C.reduced_unitary,map_one]
    rfl
  · intro x y
    simp only [star_zero,map_zero]
    change b 0 y = b x 0
    rw [map_zero,map_zero]; rfl
  · intro x y
    have h1 : star (1 : C.R m) = 1 := map_one (C.conjugation m)
    rw [h1,map_one]
    rfl
  · intro s t hs ht x y
    rw [map_add,star_add,map_add]
    change b (_ + _) y = b x (_ + _)
    rw [map_add,AddMonoidHom.add_apply,map_add]
    exact congrArg₂ (· + ·) (hs x y) (ht x y)
  · intro s hs x y
    rw [map_neg,star_neg,map_neg]
    change b (-_) y = b x (-_)
    rw [map_neg,AddMonoidHom.neg_apply,map_neg]
    exact congrArg Neg.neg (hs x y)
  · intro s t hs ht x y
    rw [map_mul,star_mul,map_mul,mul_apply,mul_apply,hs,ht]

end Coeff
end TupleLevel
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.TupleLevel.Coeff.balance
#print axioms ECPoints.PadicChart.TupleLevel.Coeff.uniform_action
