import Bridge.ProcyclicAbsoluteSel
import Selmer.AllPlacesDual

/-!
# Rotation and its contragredient on the intrinsic Selmer group

The cyclotomic root acts in the signed basis by the forward rotation
of tuple coordinates. On the character module the argument is rotated
backwards. Both formulas hold for representatives of every class.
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

open Bar FibreSubgroup AllPlaces
open OAI.NumberTheory.RankCircuits.XL Gal Reef
variable (α : Additive North.GQ →+ Fin p.val)
local notation "M₀" => absoluteModule E p C
local notation "H₀" => absoluteRep E p C α

open Duality
open scoped Fin.CommRing

theorem absolute_inverse (x : T₀) (i : Fin p.val) :
    letI := M₀
    (star C.u • x).val.val i = x.val.val (i-1) := by
  let := M₀
  have h := absolute_rotate E p C (star C.u • x)
  rw [← mul_smul,C.unitary,one_smul] at h
  have e := congrFun (congrArg Subtype.val h) (i-1)
  rw [rotate_apply,sub_add_cancel] at e
  exact e.symm

theorem absolute_forward (x : T₀) (i : Fin p.val) :
    letI := M₀
    (C.u • x).val.val i = x.val.val (i+1) := by
  let := M₀
  rw [absolute_rotate E p C,rotate_apply]

variable [E.IsElliptic]
local notation "S₀" => absoluteSelWith E p C α

/-- A representative for the rotated class, with its coordinate formula. -/
theorem forward_mk :
    letI := M₀
    ∀ (x : S₀) (z : cycles (H₀) (𝓝)), (boundaries (H₀) (𝓝)).mkQ z = x.val →
      ∃ w : cycles (H₀) (𝓝), (boundaries (H₀) (𝓝)).mkQ w = (C.u • x).val ∧
        ∀ g i, (w.val g).val.val i = (z.val g).val.val (i+1) := by
  let := M₀
  intro x z hz
  exact ⟨C.u • z,(map_smul (boundaries (H₀) (𝓝)).mkQ C.u z).trans
    (congrArg (C.u • ·) hz),fun g => absolute_forward E p C (z.val g)⟩

theorem inverse_mk :
    letI := M₀
    ∀ (x : S₀) (z : cycles (H₀) (𝓝)), (boundaries (H₀) (𝓝)).mkQ z = x.val →
      ∃ w : cycles (H₀) (𝓝), (boundaries (H₀) (𝓝)).mkQ w = (star C.u • x).val ∧
        ∀ g i, (w.val g).val.val i = (z.val g).val.val (i-1) := by
  let := M₀
  intro x z hz
  exact ⟨star C.u • z,(map_smul (boundaries (H₀) (𝓝)).mkQ (star C.u) z).trans
    (congrArg (star C.u • ·) hz),fun g => absolute_inverse E p C (z.val g)⟩


theorem dual_rotation (U : Type*) [AddCommGroup U] :
    letI := M₀
    ∀ (f : StarDual (S₀) U) (x : S₀) (z : cycles (H₀) (𝓝)),
      (boundaries (H₀) (𝓝)).mkQ z = x.val →
      ∃ (y : S₀) (w : cycles (H₀) (𝓝)), (boundaries (H₀) (𝓝)).mkQ w = y.val ∧
        (∀ g i, (w.val g).val.val i = (z.val g).val.val (i-1)) ∧
        (C.u • f) x = f y := by
  let := M₀
  intro f x z hz
  obtain ⟨w,hw,h⟩ := inverse_mk E p C α x z hz
  exact ⟨star C.u • x,w,hw,h,StarDual.smul_apply _ _ _⟩

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.forward_mk
#print axioms ECPoints.Global.NorthBridge.Signed.inverse_mk
#print axioms ECPoints.Global.NorthBridge.Signed.dual_rotation
