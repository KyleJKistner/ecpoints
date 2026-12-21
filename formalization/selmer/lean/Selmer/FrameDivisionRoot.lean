import Selmer.FrameAugment
import Selmer.GeoBaseline

/-!
# The joint subring of a cyclotomic root and a rotation

An evaluation with zero coefficient component must be divisible by
arbitrarily high powers of the rotation minus one. The second target
may be an endomorphism ring. We only commute integer scalars with its
elements.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic
open Finset

section Division
variable {R : Type*} [Ring R] (g : R)

theorem root_expansion (x : R) (hx : x ∈ Subring.closure ({g} : Set R)) :
    ∃ (i : ℤ) (y : R), y ∈ Subring.closure ({g} : Set R) ∧ x = i + (g - 1) * y := by
  let T := Subring.closure ({g} : Set R)
  induction hx using Subring.closure_induction with
  | mem z hz =>
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact ⟨1,1,T.one_mem,by rw [Int.cast_one,mul_one]; abel⟩
  | zero => exact ⟨0,0,T.zero_mem,by simp⟩
  | one => exact ⟨1,0,T.zero_mem,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨i,u,hu,ea⟩ := ha
    obtain ⟨j,v,hv,eb⟩ := hb
    exact ⟨i+j,u+v,T.add_mem hu hv,by rw [ea,eb,Int.cast_add,mul_add]; abel⟩
  | neg a _ ha =>
    obtain ⟨i,u,hu,ea⟩ := ha
    exact ⟨-i,-u,T.neg_mem hu,by rw [ea,Int.cast_neg,mul_neg]; abel⟩
  | mul a b _ hb ha h =>
    obtain ⟨i,u,hu,ea⟩ := ha
    obtain ⟨j,v,hv,eb⟩ := h
    refine ⟨i*j,i*v + u*b,T.add_mem (T.mul_mem (intCast_mem T _) hv) (T.mul_mem hu hb),?_⟩
    have e : (i : R) * b = i*j + (g-1)*(i*v) := by
      rw [eb,mul_add,← mul_assoc (i : R) (g-1), (Int.cast_commute i (g-1)).eq,mul_assoc]
    rw [ea,add_mul,e,mul_assoc (g-1) u b,Int.cast_mul,mul_add (g-1),add_assoc]

theorem root_divisor (p : ℕ) (relation : (∑ j ∈ range p, g ^ j) = 0) :
    ∃ y ∈ Subring.closure ({g} : Set R), (p : R) = (g-1) * y := by
  let T := Subring.closure ({g} : Set R)
  have hg : g ∈ T := Subring.subset_closure (Set.mem_singleton g)
  refine ⟨-(∑ i ∈ range p, ∑ j ∈ range i, g ^ j),
    T.neg_mem (T.sum_mem fun _ _ => T.sum_mem fun j _ => T.pow_mem hg j),?_⟩
  have h (m : ℕ) : (g-1) * (∑ j ∈ range m, g ^ j) = g ^ m - 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,mul_add,ih,sub_mul,one_mul,pow_succ']
      abel
  rw [mul_neg,mul_sum]
  simp only [h,sum_sub_distrib,relation,sum_const,card_range,nsmul_eq_mul,mul_one]
  abel

end Division

variable {J k : Type} {S : Type*} [CommRing J] [StarRing J] [Field k] [Ring S] {p : ℕ}
  (C : Cyclo.Data J k p) (r : S)

def graph : Subring (J × S) := Subring.closure ({(C.u,r)} : Set (J × S))

theorem graph_onto (y : C.order) : ∃ a : S, (y.val,a) ∈ graph C r := by
  obtain ⟨y,hy⟩ := y
  change y ∈ Subring.closure ({C.u} : Set J) at hy
  change ∃ a : S, (y,a) ∈ graph C r
  induction hy using Subring.closure_induction with
  | mem z hz =>
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact ⟨r,Subring.subset_closure (Set.mem_singleton _)⟩
  | zero => exact ⟨0,(graph C r).zero_mem⟩
  | one => exact ⟨1,(graph C r).one_mem⟩
  | add _ _ _ _ h k =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := k
    exact ⟨a+b,(graph C r).add_mem ha hb⟩
  | neg _ _ h =>
    obtain ⟨a,ha⟩ := h
    exact ⟨-a,(graph C r).neg_mem ha⟩
  | mul _ _ _ _ h k =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := k
    exact ⟨a*b,(graph C r).mul_mem ha hb⟩

theorem graph_relation (relation : (∑ i ∈ range p, r ^ i) = 0) :
    (∑ i ∈ range p, (C.u,r) ^ i) = 0 := by
  have h := congrArg C.order.subtype C.sum_relation
  rw [map_sum,map_zero] at h
  simp only [map_pow,show C.order.subtype C.rootInOrder = C.u from rfl] at h
  apply Prod.ext
  · change (RingHom.fst J S) (∑ i ∈ range p, (C.u,r) ^ i) = 0
    rw [map_sum]
    simp only [map_pow,show (RingHom.fst J S) (C.u,r) = C.u from rfl]
    exact h
  · change (RingHom.snd J S) (∑ i ∈ range p, (C.u,r) ^ i) = 0
    rw [map_sum]
    simp only [map_pow,show (RingHom.snd J S) (C.u,r) = r from rfl]
    exact relation


theorem graph_step (hp : Irreducible p) (relation : (∑ i ∈ range p, r ^ i) = 0)
    {v : S} (hv : (0,v) ∈ graph C r) :
    ∃ a : S, (0,a) ∈ graph C r ∧ v = (r-1) * a := by
  obtain ⟨i,y,hy,eq⟩ := root_expansion (C.u,r) (0,v) hv
  have hi : (i : k) = 0 := by
    have e := congrArg (fun z : J × S => C.ρ z.1) eq
    change C.ρ 0 = C.ρ ((i : J) + (C.u-1) * y.1) at e
    rw [map_zero,map_add,map_intCast,map_mul,map_sub,C.u_one,map_one,sub_self,
      zero_mul,add_zero] at e
    exact e.symm
  obtain ⟨j,hj⟩ := C.integer_char hp i hi
  obtain ⟨t,ht,et⟩ := root_divisor (C.u,r) p (graph_relation C r relation)
  let z : J × S := t * (j : J × S) + y
  have hz : z ∈ graph C r :=
    (graph C r).add_mem ((graph C r).mul_mem ht (intCast_mem _ j)) hy
  have ez : (0,v) = ((C.u,r)-1) * z := by
    unfold z
    rw [eq,hj,Int.cast_mul,Int.cast_natCast,et,mul_assoc,mul_add]
  have zero : z.1 = 0 := by
    apply C.uniformizer.regular
    change (C.u - 1) * z.1 = (C.u - 1) * 0
    rw [mul_zero]
    exact congrArg Prod.fst ez.symm
  exact ⟨z.2,by rw [← zero]; exact hz,congrArg Prod.snd ez⟩

theorem graph_division (hp : Irreducible p) (relation : (∑ i ∈ range p, r ^ i) = 0)
    {v : S} (hv : (0,v) ∈ graph C r) (n : ℕ) :
    ∃ a : S, v = (r-1) ^ n * a := by
  induction n generalizing v with
  | zero => exact ⟨v,by rw [pow_zero,one_mul]⟩
  | succ n ih =>
    obtain ⟨w,hw,ew⟩ := graph_step C r hp relation hv
    obtain ⟨a,ha⟩ := ih hw
    exact ⟨a,by rw [ew,ha,pow_succ',mul_assoc]⟩

end Selmer.SwitchRing.Frame.Arithmetic

#print axioms Selmer.SwitchRing.Frame.Arithmetic.graph_onto
#print axioms Selmer.SwitchRing.Frame.Arithmetic.graph_step
#print axioms Selmer.SwitchRing.Frame.Arithmetic.graph_division

