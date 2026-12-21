import Bridge.ProcyclicHarmonicQuotient
import Bridge.PowerReplacementOrientation
import Bridge.NorthMarkedFields
import Bridge.ProcyclicSamplingGamma

/-!
# Conjugacy invariance of the residual width over the cyclotomic cut
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter Finset
open scoped Topology Classical


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Curve ECPoints.Curve.Record OAI.NumberTheory.RankCircuits.XL
open ECPoints.Global.NorthBridge MarkedData
open Reef
open ECPoints.Curve.Record.Kummer

theorem conj_width (p : Nat.Primes) (f g : (Module.End (ZMod p) (Leaf p))ˣ) :
    Sampling.width p (g⁻¹ * f * g).val = Sampling.width p f.val := by
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv g
  refine LinearEquiv.finrank_eq (e.ofSubmodules _ _ ?_)
  ext x
  rw [Submodule.mem_map_equiv,LinearMap.mem_ker,LinearMap.sub_apply,
    Module.End.one_apply,sub_eq_zero,LinearMap.mem_ker,LinearMap.sub_apply,
    Module.End.one_apply,sub_eq_zero]
  change e.symm (f.val (e (e.symm x))) = e.symm x ↔ f.val x = x
  rw [e.apply_symm_apply,e.symm.injective.eq_iff]

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (n : ℕ)
local notation "J" => MonoidHom.range (Curve.joint E p (level p n))
local notation "Lin" => LinearImage E p n
local notation "Tag" => (ZMod (p.val ^ (n+1)))ˣ

def projection : (J) →* (Tag) :=
  (MonoidHom.snd _ _).comp (J).subtype

def checkWidth (d : ℕ) (g : (J)) := Sampling.width p g.val.1.val = d

def splitWidth (d : ℕ) (g : (J)) :=
  checkWidth E p n d g ∧ projection E p n g = 1


theorem stable_width (d : ℕ) : Stable (splitWidth E p n d) := by
  intro x g
  unfold splitWidth checkWidth
  rw [map_mul,map_mul,map_inv,mul_comm _ (projection E p n g),← mul_assoc,
    mul_inv_cancel,one_mul]
  exact and_congr_left fun _ => congrArg (· = d) (conj_width p x.val.1 g.val.1) |>.to_iff

theorem width_at (q : Nat.Primes) (d : ℕ) (hne : q ≠ p) :
    splitWidth E p n d ((Curve.joint E p (level p n)).rangeRestrict (Frob q)) ↔
      MarkedData.width E p q = d ∧ (p.val^(n+1)) ∣ q.val-1 := by
  exact and_congr Iff.rfl (PowerLocal.Replacement.level_frob p n hne)

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.conj_width
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.stable_width
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.width_at
