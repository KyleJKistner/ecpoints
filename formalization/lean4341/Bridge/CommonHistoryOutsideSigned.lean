import Bridge.CommonHistoryOutsideTransfer
import Bridge.CyclicResidual
import Bridge.NorthAny

/-!
# The actual fixed-point Selmer size in prime order
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7900

namespace ECPoints.Conductor.HaarFinite.Outside
open ECPoints.Statement ECPoints.PowerLocal Tame
open OAI.NumberTheory.RankCircuits.XL North
open Function Filter
open scoped Classical Topology

variable {G : Type} [CommGroup G] [Fintype G] {X : ℝ}
  (p : Nat.Primes) (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

open ECPoints.CyclicRank ECPoints.Curve
open ECPoints.Global.NorthBridge ECPoints.Global.NorthBridge.Signed
open ECPoints.Global.RelativeVariety.Residues ECPoints.RelativeTwist.Prime
open Selmer.Primitive
open scoped ECPoints.Tate Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (hi : (residual E p).IsIrreducible)
local notation "C₀" => Multiplicative (ZMod p.val)
local notation "λ₀" => MulEquiv.toMonoidHom (firstMap p)
variable (f : GQ →* Multiplicative (ZMod p.val))

def sign : Additive GQ →+ Fin p.val :=
  (collapse p).toAddMonoidHom.comp (decode p 0 ((λ₀).comp f))

def fixedSize : ℕ := Nat.card (tupleSel E p (sign p f))

include hi hp

theorem finite_signed (hf : IsLocallyConstant f) :
    Finite (tupleSel E p (sign p f)) := by
  have hv := decode_lc p 0 ((λ₀).comp f) (hf.comp (λ₀))
  have hl : LC₁ (𝓝) (fun g => sign p f (Additive.ofMul g)) :=
    fun g => (hv g).mono fun _ he => congrArg (collapse p) he
  obtain ⟨_,_,_,_,_,fin,_⟩ :=
    SwitchInput.absolute_family E p (sign p f) hl Set.finite_empty (ι := Fin 1) hp hi
  exact fin

theorem size_eq (hf : IsLocallyConstant f) :
    fixedSize p E f = p.val ^ signedDim E p ((λ₀).comp f) := by
  let := finite_signed p hp E hi f hf
  rw [fixedSize,Module.natCard_eq_pow_finrank (K := ZMod p)]
  simp [signedDim,sign]
  rfl

#print axioms finite_signed
#print axioms size_eq

end ECPoints.Conductor.HaarFinite.Outside
