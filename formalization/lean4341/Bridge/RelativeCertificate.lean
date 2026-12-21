import Bridge.RelativeBounds
import Bridge.NorthDeterminant

/-!
# A one-precision certificate at every cyclic prime-power order

The test uses the cokernel of a proposed presentation of the actual
absolute relative primary-tuple Selmer dual. Constructing such a family
of matrices requires the higher-order arithmetic input separately.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
namespace ECPoints.RelativeTwist
open Selmer KummerPreimage Primitive FibreSubgroup
open Function Filter Topology
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.PrimePowerSwitch
open scoped Fin.CommRing Classical

variable (E : WeierstrassCurve ℚ) (p : Nat.Primes) (a : ℕ)
local notation "N" => p.val^(a+1)
local notation "B" => kernel (pow_succ p.val a)
variable (χ : Additive GQ →+ Fin (p.val ^ (a+1)))
local notation "V" => sel (B) E p χ
local notation "T" => rotation (B) E p χ 1
variable (K : Coef.Model p.val (p.val ^ (a+1)))
local notation "C" => K.C
local notation "hp" => Iff.mpr (Nat.irreducible_iff_nat_prime p.val) p.property
local notation "hN" => (rfl : (N) = p.val ^ (a+1))

open ECPoints.Global ECPoints.Global.NorthBridge Selmer.Duality Normalize
open Selmer.SwitchRing Selmer.SwitchRing.Frame Matrix

variable {m d : ℕ}

def Presents (m : ℕ) (Y : Matrix (Fin d) (Fin d) (K.C.R m)) : Prop :=
  letI := selModule E p a χ K
  letI := Characters.contragredient p.val K.A (V)
  letI : Module K.A (Coker Y) := Module.compHom (Coker Y) ((C).fJ m)
  Nonempty (Coker Y ≃ₗ[K.A] ModScalar ((V) →+ SAV.Selmer.QpZp p.val) ((C).π ^ m))

variable (Y : Matrix (Fin d) (Fin d) (K.C.R m)) (hY : Presents E p a χ K m Y)
include hY

theorem exponent {r : ℕ} (lt : r < m) :
    (∀ y : Coker Y, (C).fJ m ((C).π ^ r) • y = 0) ↔ Bounded E p a χ K r := by
  let := selModule E p a χ K
  let := Characters.contragredient p.val K.A (V)
  let _ : Module K.A (Coker Y) := Module.compHom (Coker Y) ((C).fJ m)
  obtain ⟨e⟩ := hY
  exact (Characters.kill_equiv e ((C).π ^ r)).trans
    (Characters.sav_exponent p.val (C) lt (scalar_primary E p a χ K))

theorem det_nonzero (hm : 0 < m) (hd : Y.det ≠ 0) :
    Bounded E p a χ K (m-1) :=
  (exponent E p a χ K Y hY (Nat.sub_lt hm Nat.zero_lt_one)).mp
    (fun x => Characters.kill_dvd (Signed.top_power p K _ hd) (Signed.annihilate Y x))

end ECPoints.RelativeTwist

#print axioms ECPoints.RelativeTwist.exponent
#print axioms ECPoints.RelativeTwist.det_nonzero
