import Bridge.CommonHistoryUniversal
import Bridge.CommonHistorySigned
import Bridge.PrimeColumnPrefix
import Bridge.PrimeColumnMorphism
import Bridge.PrimeColumnBasis
import Bridge.PrimeJoined

/-!
# A finite arithmetic realization in a prescribed absolute residual basis

A basis of the original residual Selmer group fixes the coordinates used
by all supports, levels and choices of the auxiliary marks.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2850000
set_option synthInstance.maxHeartbeats 360000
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

namespace SwitchSource

variable (S : SwitchSource E χ δ) (K : Coef.Model p.val (p.val ^ (k+1)))
  (odd : 2 < p.val) (hm : 0 < m)
  (b : Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))

attribute [local instance] SwitchSource.finite

local notation "G" => Higher.diagram E p k S.prime S.good K S.baseline S.lc S.marks S.quiet
local notation "A" => Higher.matrix E p k S.prime S.good K S.baseline
local notation "D" => Higher.multiplier E p k S.prime S.good K
local notation "F" => Higher.fixedDiagram E p k S.prime S.good K S.baseline S.lc S.marks
  S.quiet m S.changeBy S.cont S.fixed
local notation "b₀" => CommonHistory.frame E p k (decode p k χ) S.baseline S.original S.prime
  S.good K S.lc S.marks S.quiet odd (fun _ h => h) b

structure Framed (Δ : Matrix (Fin d) (Fin d) (Frame.B K.C m I)) where
  n : ℕ
  hn : 0 < p.val ^ (n+1)
  prime : Surjective (Int.cast : ℤ → ZMod p)
  φ : ZMod (p.val ^ (n+1)) →+* Frame.B K.C m I
  source : Chart.Family (reduceV K.C hm I) (RingHom.ker (Frame.ρ K.C hm I))
    (form (Frame.B K.C m I)) (bigChar K.C (D) I m) (form (ZMod p)) (smallChar K.C (D))
    (F).source (G)
  input : (Prime.normalized S.prime point S.marks odd S.marks.q₀ n).Input hn φ
    (transition K.C hm (A) (ν S.changeBy) (D) prime) source
  realizes : input.model.Realizes (b₀) Δ

omit [Fintype I] [DecidableEq I] in
theorem at_prime (q : Nat.Primes) :
    (Frame.action (A) K.C.ρ).comp (Prime.loc point S.sites q) = localRep E p q := by
  rw [Higher.residual E p k S.prime S.good K S.baseline, action_prime]

omit [Fintype I] [DecidableEq I] in
theorem either_silent (v : S.sites) :
    (∀ g, ν S.changeBy ((Prime.sites point S.marks).loc v g) = 1) ∨
      (G).pos v = Positive.silent _ _ := by
  by_cases h : v ∈ S.quiet
  · exact Or.inr (Higher.quiet_residual E p k S.prime S.good K S.baseline S.lc
      S.marks S.quiet v h)
  exact Or.inl (S.fixed v h)

end SwitchSource
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.SwitchSource.Framed
#print axioms ECPoints.Conductor.HaarFinite.SwitchSource.at_prime
#print axioms ECPoints.Conductor.HaarFinite.SwitchSource.either_silent
