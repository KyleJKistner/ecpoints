import Bridge.ProcyclicChart
import Bridge.TupleCoefficient
import Bridge.Twist
import Mathlib.GroupTheory.Torsion

/-!
# Primary torsion on all geometric zero-sum tuples

On the full augmentation tuple group, rotation minus one to the power
(p−1)n has the same kernel as multiplication by p^n. Every primary tuple
therefore comes from the restricted group of points, even at unbounded
precision. These statements do not refer to a twisting character.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 250000

namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Filter Topology Boundary ContinuousFibre Normalize
open ECPoints.PadicChart
open OAI.NumberTheory.RankCircuits.XL
open KummerPreimage.Tower

section Tuples
variable (p : Nat.Primes) {A : Type} [AddCommGroup A]

theorem primary_kernel (n : ℕ) (x : Tuples p.val A) :
    (TupleLevel.pi p.val A ^ ((p.val - 1) * n)) x = 0 ↔ (p.val ^ n : ℕ) • x = 0 := by
  let C := (Tate.model p).C
  let := tupleModule C p.property A
  obtain ⟨w,hw⟩ := C.order_unit p.property (Nat.card_zmod _)
  rw [TupleLevel.Coeff.pi_pow C,pow_mul,hw,mul_pow,mul_comm,mul_smul,← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul]
  constructor
  · intro hx
    exact (w.isUnit.pow n).smul_eq_zero.mp hx
  · intro hx
    rw [hx,smul_zero]

theorem primary_iff (x : Tuples p.val A) :
    x ∈ AddCommGroup.primaryComponent (Tuples p.val A) p.val ↔
      ∃ n : ℕ, (TupleLevel.pi p.val A ^ n) x = 0 := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨_,(primary_kernel p n x).mpr h⟩
  · rintro ⟨n,h⟩
    exact ⟨n,TupleLevel.level_pow (m := n) (p := p.val) (A := A) ⟨x,h⟩⟩

end Tuples

variable (E : WeierstrassCurve ℚ) (p : Nat.Primes) {s : Set Nat.Primes}

abbrev absoluteTuples := Tuples p.val (Tate.Geom E)

noncomputable abbrev absolutePrimary : AddSubgroup (absoluteTuples E p) :=
  AddCommGroup.primaryComponent (absoluteTuples E p) p.val

noncomputable abbrev tupleInclusion (s : Set Nat.Primes) :
    Tuples p.val (unramifiedPoints E s) →+ absoluteTuples E p :=
  Twist.map (unramifiedPoints E s).subtype

theorem tuple_injective (s : Set Nat.Primes) : Injective (tupleInclusion E p s) :=
  Twist.map_injective Subtype.val_injective


theorem inclusion_pi (s : Set Nat.Primes) (n : ℕ) (x : Tuples p.val (unramifiedPoints E s)) :
    tupleInclusion E p s ((TupleLevel.pi p.val (unramifiedPoints E s) ^ n) x) =
      (TupleLevel.pi p.val (Tate.Geom E) ^ n) (tupleInclusion E p s x) :=
  TupleLevel.pow_map (tupleInclusion E p s) (TupleLevel.map_pi (tupleInclusion E p s) (fun _ => rfl)) n x

theorem inclusion_primary (s : Set Nat.Primes) (x : Tuples p.val (unramifiedPoints E s)) :
    tupleInclusion E p s x ∈ absolutePrimary E p ↔
      ∃ n : ℕ, (TupleLevel.pi p.val (unramifiedPoints E s) ^ n) x = 0 := by
  rw [primary_iff p]
  apply exists_congr
  intro n
  rw [← inclusion_pi,← map_zero (tupleInclusion E p s),(tuple_injective E p s).eq_iff]

variable [E.IsElliptic] (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)

include hp good in
theorem primary_lift (x : absolutePrimary E p) :
    ∃ y, tupleInclusion E p s y = x.val := by
  obtain ⟨n,hn⟩ := x.property
  let b : Fin p.val → unramifiedPoints E s := fun i =>
    ⟨x.val.val i,torsion_mem E p hp good n (congrFun (congrArg Subtype.val hn) i)⟩
  have hb : ∑ i, b i = 0 := by
    apply (unramifiedPoints E s).subtype_injective
    rw [map_sum,map_zero]
    exact x.val.property
  exact ⟨⟨b,hb⟩,rfl⟩

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.primary_kernel
#print axioms ECPoints.Global.NorthBridge.Signed.primary_iff
#print axioms ECPoints.Global.NorthBridge.Signed.inclusion_primary
#print axioms ECPoints.Global.NorthBridge.Signed.primary_lift
