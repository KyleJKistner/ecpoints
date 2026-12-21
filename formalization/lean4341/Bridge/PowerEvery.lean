import Bridge.PowerArithmetic
import Bridge.PowerSupport
import Bridge.PowerJoint

/-!
# One integral matrix for an arbitrary family of quiet variations

Factor the characters simultaneously, then use local arithmetic duality
and the geometric comparison. The matrix size is the actual residual
Selmer dimension of the baseline. No generation condition is imposed on
the parameter directions or the character images.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate

open Additive Selmer.Primitive

open Selmer.SwitchRing.Frame.Arithmetic

open Selmer KummerPreimage Signed

open ResidualRows SwitchInput Selmer.SwitchRing Selmer.SwitchRing.Frame Normalize Matrix Duality

namespace Higher
open scoped Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (a : ℕ)
  (K : Coef.Model p.val (p.val^(a+1))) (odd : 3 ≤ p.val)
  (ξ : Additive North.GQ →+ Fin (p.val ^ (a+1))) {ι : Type} [Fintype ι] [DecidableEq ι]
  (θ : ι → Additive North.GQ →+ Fin (p.val^(a+1)))

theorem every (hi : (Curve.residual E p).IsIrreducible)
    (hc : LC₁ (𝓝) (fun g => ξ (ofMul g))) (ht : ∀ i, LC₁ (𝓝) (fun g => θ i (ofMul g)))
    (away : ∀ q, ¬ Quiet E p q → ∀ i j, θ i (ofMul (North.loc q j)) = 0) :
    Joint E p a K ξ (total ξ θ) ∧
    Geometric E p a K (total ξ θ) (Module.finrank (ZMod p) (tupleSel E p a ξ)) odd := by
  obtain ⟨u,hu,hs⟩ := supported p a ξ θ hc ht
  obtain ⟨B,sub,_⟩ := SwitchInput.untwisted E p (ι := Fin 1) odd hi u hu
  obtain ⟨⟨χ,hχ,eq⟩,rest⟩ := hs B.s sub
  choose ψ lcψ he using rest
  let Q : Set B.s := {v | Quiet E p v.val}
  have fixed : ∀ v ∉ Q, ∀ g, ν ψ ((Prime.sites point B.M).loc v g) = 1 := by
    intro v hv g
    apply (unchanged _ _).mpr
    intro i
    exact (factors_loc p a (θ i) (ψ i) (he i) v.val g).trans (away v.val hv i g)
  have h0 : B.M.q₀ ∈ Q := B.hquiet _ B.h0
  let : Fintype B.s := B.fs
  have h := joint E p a B.hp B.good K χ hχ B.M Q ψ lcψ fixed (fun _ hv => hv) odd h0
  have eqβ : pulled p a χ ψ = total ξ θ := by
    funext e
    apply AddMonoidHom.ext
    intro g
    change total χ ψ e (ofMul (π B.s g.toMul)) = total ξ θ e (ofMul g.toMul)
    rw [total_apply,total_apply]
    exact congrArg₂ (·+·) (DFunLike.congr_fun eq g)
      (Finset.sum_congr rfl fun i _ => congrArg (e i * ·) (DFunLike.congr_fun (he i) g))
  have eqα : absolute p a χ = ξ := eq
  rw [eqα,eqβ] at h
  refine ⟨h,integral E p a K _ _ odd h.2.2 ?_⟩
  rw [← eqβ]
  exact pulled_lc p a χ hχ ψ lcψ

end Higher
end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.Higher.every
