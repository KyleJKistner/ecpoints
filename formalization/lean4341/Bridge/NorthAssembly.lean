import Bridge.ProcyclicSites
import Bridge.NorthLocalTest
import Bridge.NorthConstant
import Bridge.Model

/-!
# Simultaneous presentation on a specified family of switches

The support and characters are the only input besides the curve, odd
prime and precision. The residual group, local charts and ranks, trace
and integral Galois frame use the same arithmetic data.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8600
set_option synthInstance.maxHeartbeats 290000
namespace ECPoints.Global.NorthBridge.SwitchInput
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate

open Additive Selmer.Primitive

open Selmer.SwitchRing.Frame.Arithmetic

open Selmer KummerPreimage Signed

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {ι : Type} [Fintype ι] (D : SwitchInput E p ι) (odd : 2 < p.val)
  {t : Set Nat.Primes} (ht : t ⊆ D.s)
  (χ : Additive (GKS (supQ t)) →+ Fin p.val)
  (hc : LC₁ (𝓝) (fun g => χ (ofMul g)))


open Selmer.SwitchRing Selmer.SwitchRing.Frame ResidualRows Normalize

variable (K : Coef.Model p.val p.val) [DecidableEq ι]
  {m : ℕ} (hm : 0 < m) (n : ℕ) (bound : m ≤ (p.val-1)*(n+1))

local notation "C" => K.C
local notation "D₀" => tateData E p D.hp D.good
local notation "P" => unramifiedPoints E D.s
local notation "H" => Signed.data E p D.hp D.good (C) K.complete D.χ D.lc
local notation "U" => tupleModel (C) (TateData.prime (D₀)) (P)
local notation "u" => Signed.frame E p D.hp D.good (C) K.complete D.χ D.lc
local notation "A" => Signed.matrix E p D.hp D.good (C) K.complete D.χ
local notation "ρ" => Signed.act E p D.hp D.good (C) K.complete D.χ D.lc
local notation "d" => Signed.multiplier E p D.hp D.good (C) K.complete
local notation "G" => Signed.diagram E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet
local notation "Q" => fixedDiagram E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet m
  D.ψ D.lcψ D.fixed
local notation "Y" => computedSites E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet
  D.ψ D.lcψ D.fixed hm D.hquiet
local notation "b" => Prime.basis point D.hp D.M (G) odd (Set.toFinite D.s)


/-- A simultaneous presentation with the actual signs, trace, family
of charts and geometric places. The size uses the residual Selmer
dimension in the computed diagram. -/
def Presentation : Prop :=
  letI := D.fs
  letI := tupleModule (C) (D₀).prime (P)
  TupleTransport (C) (D₀) K.complete D.χ D.ψ D.lc (U) (A) (u) (ρ) ∧
  (2 ≤ m → Injective (specialize (ι := ι) ((C).reduced_root m))) ∧
  Prime.Presented D.hp D.M n (C) hm (A) (ν D.ψ) (d) (Q) (G) (H) (u) (ρ)
    bound (Y) odd (b)

theorem assemble : Presentation E p D odd K hm n bound := by
  let := D.fs
  let := tupleModule (C) (D₀).prime (P)
  exact intrinsic_family E p D.hp D.good (C) K.complete D.χ D.lc D.M D.ψ n hm bound
    (Q) (G) (Y) (fun _ => rfl) odd
    (silent E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet D.h0)

omit [Fintype ι] [DecidableEq ι] in
def selmerEquiv : GlobalSelmer (G) ≃ₗ[ZMod p] tupleSel E p (Signed.absolute p D.χ) :=
  residualEquiv E p D.hp D.good (C) K.complete D.χ D.lc D.M D.quiet odd D.hquiet

end ECPoints.Global.NorthBridge.SwitchInput

#print axioms ECPoints.Global.NorthBridge.SwitchInput.assemble
#print axioms ECPoints.Global.NorthBridge.SwitchInput.selmerEquiv
