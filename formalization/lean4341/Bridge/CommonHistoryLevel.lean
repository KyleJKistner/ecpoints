import Bridge.CommonHistoryModel
import Bridge.CommonHistoryFamily

/-!
# Finite presentations retaining the original basis at every depth
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7100000
set_option synthInstance.maxHeartbeats 460000
set_option maxRecDepth 9000
set_option maxErrors 6

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open ECPoints.Global.RelativeVariety Residues
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.ContinuousFibre Selmer.ResidualRows
open Selmer.Frobenius Selmer.ProjectiveTables
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Selmer.Normalize Matrix DualNumber TrivSqZeroExt
open Function Module Filter Topology
open ECPoints.Global.Prime.Excision
open scoped Classical Fin.CommRing ECPoints.Tate Selmer.Pairing

variable {p : Nat.Primes} {k d m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}

open Selmer.Duality Selmer.KummerPreimage
open ECPoints.PrimePowerSwitch

namespace SwitchSource

variable (S : SwitchSource E χ δ) (odd : 2 < p.val)
  (b : Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))

attribute [local instance] SwitchSource.finite

local notation "K" => Coef.standard p.val k
local notation "b₀" => CommonHistory.frame E p k (decode p k χ) S.baseline S.original S.prime
  S.good (K) S.lc S.marks S.quiet odd (fun _ h => h) b
local notation "B₀" => RelativeTwist.kernel (pow_succ p.val k)
local notation "β" => Higher.pulled p k S.baseline S.changeBy

def basedRealization (n : ℕ) (A : FiniteSwitchMatrix p k d (n + 1) I) : Prop :=
  Nonempty (S.Framed (K) odd (Nat.succ_pos n) b A)

theorem framed_level (n : ℕ) :
    ∃ A : FiniteSwitchMatrix p k d (n + 1) I,
      S.basedRealization odd b n A ∧ FinitePresent E (β) n A := by
  let := tupleOrder (K).C (tateData E p S.prime S.good)
    (rfl : p.val ^ (k+1) = p.val ^ (k+1)) (K).primitive (unramifiedPoints E S.sites)
  obtain ⟨_, data₁, W, src, sk, red, all⟩ := Higher.basedFamily E p k S.prime S.good (K)
    S.baseline S.lc S.marks S.quiet S.changeBy S.cont S.fixed (Nat.succ_pos n)
    (fun _ h => h) odd (n + 1) (levelBound p k (n + 1)) S.silent (b₀)
  let D := Higher.data E p k S.prime S.good (K) S.baseline S.lc
  refine ⟨W, ⟨⟨n+1,pow_pos p.property.pos _,digits_surjective (K).C D.prime D.order D.size,
    _,_,data₁,src⟩⟩, sk, red, fun e => ?_⟩
  obtain ⟨_, _, _, ⟨iso⟩⟩ := all e
  let Y := W.map (specialize ((K).C.reduced_root (n + 1)) e)
  let Z := RelativeTwist.sel (B₀) E p ((β) e)
  let := RelativeTwist.selModule E p k ((β) e) (K)
  let := Characters.contragredient p.val (K).A Z
  let _ : Module (K).A (Coker Y) := Module.compHom (Coker Y) ((K).C.fJ (n + 1))
  have mid := Higher.dualEquiv E p k S.prime S.good (K) S.baseline S.lc S.marks S.quiet
    S.changeBy S.cont S.fixed (Nat.succ_pos n) (fun _ h => h) e odd (Pruefer p.val)
    ((K).C.π ^ (n + 1))
  exact ⟨(iso.trans mid).trans (Characters.finiteDualEquiv p.val (K).A Z ((K).C.π ^ (n + 1)))⟩

end SwitchSource
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.SwitchSource.framed_level
