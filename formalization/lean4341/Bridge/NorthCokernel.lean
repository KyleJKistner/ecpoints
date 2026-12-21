import Bridge.NorthDetection
import Bridge.ProcyclicAbsoluteDual
import Bridge.ProcyclicAbsoluteTorsion

/-!
# The finite matrix presents the true primary-tuple Selmer dual

The target uses the full absolute group, signed geometric tuples and
all finite local Kummer conditions. Characters take values in the
arithmetic library's ℚₚ/ℤₚ with the contragredient action.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8200
set_option synthInstance.maxHeartbeats 230000
namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology
open Selmer KummerPreimage Primitive Matrix Duality Normalize
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open scoped Classical ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (K : Coef.Model p.val p.val) (α : Additive North.GQ →+ Fin p.val)
  {m d : ℕ}

local notation "C" => K.C
local notation "S" => absoluteSelWith E p K.C α
local notation "T" => SAV.Selmer.QpZp p.val

/-- Arithmetic interpretation of a specialized matrix. -/
def Presents (m : ℕ) (Y : Matrix (Fin d) (Fin d) (K.C.R m)) : Prop :=
  letI := absoluteModule E p (C)
  letI := Characters.contragredient p.val K.A (S)
  letI : Module K.A (Coker Y) := Module.compHom (Coker Y) ((C).fJ m)
  Nonempty (Coker Y ≃ₗ[K.A] ModScalar ((S) →+ T) ((C).π ^ m))

theorem primary :
    letI := absoluteModule E p (C)
    ∀ a : (S), ∃ n : ℕ, (C).π ^ n • a = 0 := by
  let := absoluteModule E p (C)
  intro a
  obtain ⟨n,hn⟩ := absolute_h1_primary E p (C) (absoluteRep E p (C) α) a.val
  exact ⟨n,Subtype.ext hn⟩

theorem padic (f : ℤ_[p] →+* K.A) (x : ℤ_[p]) :
    letI := absoluteModule E p (C)
    letI := Characters.contragredient p.val K.A (S)
    ∀ y : (S) →+ T, f x • y = x • y := by
  let := absoluteModule E p (C)
  exact Characters.padic_action p.val f (absolute_sel_p_primary E p (C) α) x

/-- One precision suffices to certify a strictly smaller exponent. -/
theorem exponent (Y : Matrix (Fin d) (Fin d) (K.C.R m)) (h : Presents E p K α m Y)
    {r : ℕ} (lt : r < m) :
    letI := absoluteModule E p (C)
    (∀ y : Coker Y, (C).fJ m ((C).π ^ r) • y = 0) ↔
      ∀ a : (S), (C).π ^ r • a = 0 := by
  let := absoluteModule E p (C)
  let := Characters.contragredient p.val K.A (S)
  let _ : Module K.A (Coker Y) := Module.compHom (Coker Y) ((C).fJ m)
  obtain ⟨e⟩ := h
  exact (Characters.kill_equiv e ((C).π ^ r)).trans
    (Characters.sav_exponent p.val (C) lt (primary E p K α))

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.padic
#print axioms ECPoints.Global.NorthBridge.Signed.exponent
