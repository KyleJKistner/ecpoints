import Bridge.ProcyclicPrimaryAction
import Bridge.ProcyclicOrderModule
import Bridge.ProcyclicCycloLinear

/-!
# The intrinsic cyclotomic action on primary tuples

The module structure is defined solely from the geometric points and
the coefficient data. Rotation is the chosen root. Rotation minus one
is the uniformizer. The Galois action is linear because it commutes
with rotation, and the signed tower equivalence is linear as well.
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

variable (E : WeierstrassCurve ℚ) (p : Nat.Primes)
  {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
local notation "A₀" => absoluteTuples E p
local notation "T₀" => absolutePrimary E p
local notation "O₀" => Cyclo.Data.integralOrder C p.property (Nat.card_zmod _)

theorem stable_order (r : C.order) (x : T₀) :
    letI := tupleModule C p.property (Tate.Geom E)
    r • x.val ∈ (T₀) := by
  let := tupleModule C p.property (Tate.Geom E)
  obtain ⟨n,h⟩ := x.property
  exact ⟨n,by rw [smul_comm,h,smul_zero]⟩

theorem order_torsion (x : T₀) :
    letI := tupleModule C p.property (Tate.Geom E)
    ∃ n : ℕ, (O₀).σ ^ n • x.val = 0 := by
  let := tupleModule C p.property (Tate.Geom E)
  obtain ⟨n,h⟩ := (primary_iff p x.val).mp x.property
  exact ⟨n,(TupleLevel.Coeff.pi_pow C n (Tate.Geom E) x.val).symm.trans h⟩

@[instance_reducible] noncomputable def absoluteModule : Module J (T₀) :=
  letI := tupleModule C p.property (Tate.Geom E)
  PrimaryOrder.module (O₀) (T₀) (stable_order E p C) (order_torsion E p C)

local notation "M₀" => absoluteModule E p C

theorem absolute_rotate (x : T₀) :
    letI := M₀
    (C.u • x).val = rotate p.val (Tate.Geom E) x.val := by
  let := M₀
  let := tupleModule C p.property (Tate.Geom E)
  exact (PrimaryOrder.scale_order (O₀) (T₀) (stable_order E p C) (order_torsion E p C)
    C.rootInOrder x).trans (tuple_root C p.property (Tate.Geom E) x.val)


theorem absolute_pi (x : T₀) (n : ℕ) :
    letI := M₀
    (C.π ^ n • x).val = (TupleLevel.pi p.val (Tate.Geom E) ^ n) x.val := by
  let := M₀
  induction n with
  | zero => rw [pow_zero,one_smul,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_smul,TupleLevel.mul_apply]
    change ((C.u - 1) • (C.π ^ n • x)).val = _
    rw [sub_smul,one_smul,AddSubgroup.coe_sub,absolute_rotate E p C,ih]
    rfl

theorem absolute_torsion (x : T₀) :
    letI := M₀
    ∃ n : ℕ, C.π ^ n • x = 0 := by
  let := M₀
  obtain ⟨n,h⟩ := (primary_iff p x.val).mp x.property
  exact ⟨n,Subtype.ext ((absolute_pi E p C x n).trans h)⟩

variable (α : Additive North.GQ →+ Fin p.val)

theorem absolute_commutes (g : North.GQ) (x : T₀) :
    letI := M₀
    absoluteAction E p α g (C.u • x) = C.u • absoluteAction E p α g x := by
  let := M₀
  apply Subtype.ext
  rw [absolute_action_val,absolute_rotate E p C,absolute_rotate E p C,absolute_action_val]
  exact Twist.commute (Tate.act E) α g x.val

noncomputable def absoluteRep :
    letI := M₀
    North.GQ →* Module.End J (T₀) :=
  letI := M₀
  { toFun := fun g => {
      toFun := absoluteAction E p α g
      map_add' := map_add _
      map_smul' := PrimaryOrder.linear_of_root C (C.digits (C.prime p.property (Nat.card_zmod _)))
        (absolute_torsion E p C) (absoluteAction E p α g) (absolute_commutes E p C α g) }
    map_one' := LinearMap.ext fun x => show absoluteAction E p α 1 x = x from by
      rw [map_one]; rfl
    map_mul' := fun g h => LinearMap.ext fun x =>
      show absoluteAction E p α (g*h) x = absoluteAction E p α g (absoluteAction E p α h x) from by
        rw [map_mul]; rfl }


theorem absolute_rep_val (g : North.GQ) (x : T₀) :
    letI := M₀
    (absoluteRep E p C α g x).val = absoluteTwist E p α g x.val := rfl

section Comparison
variable [E.IsElliptic] {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  (complete : Complete C.π) (χ : Additive (GKS (supQ s)) →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

local notation "V₀" => signedGroup E p hp good C complete χ lc
local notation "b₀" => primaryEquiv E p hp good C complete χ lc
local notation "c₀" => signedCompatible E p hp good C complete χ lc

noncomputable def primaryLinear :
    letI := M₀
    (V₀) ≃ₗ[J] (T₀) :=
  letI := M₀
  { toAddEquiv := (b₀)
    map_smul' := PrimaryOrder.linear_of_root C (C.digits (C.prime p.property (Nat.card_zmod _)))
      (primary (c₀)) (b₀).toAddMonoidHom (fun x => Subtype.ext
        ((primary_rotate E p hp good C complete χ lc x).trans (absolute_rotate E p C _).symm)) }

end Comparison
end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.absoluteModule
#print axioms ECPoints.Global.NorthBridge.Signed.absolute_rotate
#print axioms ECPoints.Global.NorthBridge.Signed.absoluteRep
#print axioms ECPoints.Global.NorthBridge.Signed.primaryLinear
