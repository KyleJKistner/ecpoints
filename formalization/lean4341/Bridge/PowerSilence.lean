import Bridge.PowerAction
import Bridge.PowerSites
import Bridge.TowerZero
import Bridge.NorthVanishing

/-!
# Twisted local tests at quiet primes

The actual residual action is independent of the exponent of the
primitive layer. A quiet site therefore has zero first cohomology
on each specialized divisible module.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 175000
namespace ECPoints.Global.NorthBridge.Higher

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame
open Selmer.SwitchRing.Frame.Arithmetic (TateData baseline ν total)
open Function Topology ECPoints.PrimePowerSwitch

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (a : ℕ) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  (K : Coef.Model p.val (p.val ^ (a+1)))
  (χ : Additive (GKS (supQ s)) →+ Fin (p.val ^ (a+1)))
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

local notation "D₀" => tateData E p hp good
local notation "P" => unramifiedPoints E s
local notation "R" => GKS (supQ s)
local notation "nS" => p.val^(a+1)
local notation "N₀" => (rfl : p.val^(a+1) = p.val^(a+1))
local notation "C" => K.C
local notation "T" => Core p.val (p.val^a) (nS) (P)
local notation "M₀" => tupleOrder (C) (D₀) (N₀) K.primitive (P)
local notation "rot" => tupleOrder_spec (C) (D₀) (N₀) K.primitive
local notation "plain₀" => plain (C) (D₀) (N₀) K.primitive K.complete (rot)
local notation "f" => coefficient (D₀) (C) K.complete

local notation "D" => data E p a hp good K χ lc
local notation "A₀" => matrix E p a hp good K χ
local notation "dᵤ" => multiplier E p a hp good K
local notation "u" => frame E p a hp good K χ lc
local notation "ρ₀" => act E p a hp good K χ lc

open Filter Boundary ContinuousFibre Normalize
open scoped Classical


open OAI.NumberTheory.RankCircuits.XL
open ECPoints.RelativeTwist (kernel Tuples translate toTuple primitiveEquiv)
open Tower FibreSubgroup
open scoped Fin.CommRing ECPoints.Tate

local notation "B" => kernel (pow_succ p.val a)
local notation "T₀" => RelativeTwist.torsion (B) E p
local notation "I" => Iff.mpr (Nat.irreducible_iff_nat_prime p.val) p.property

local notation "W₀" => signedTower E p a hp good K χ lc
local notation "c₀" => signedCompatible E p a hp good K χ lc
local notation "V₀" => signedGroup E p a hp good K χ lc
local notation "b₀" => primaryEquiv E p a hp good K χ lc

variable {ι : Type} [Fintype ι]
  (ψ : ι → Additive (GKS (supQ s)) →+ Fin (p.val^(a+1)))
  (e : ι → Fin (p.val^(a+1))) (m : ℕ)

local notation "η₀" => total χ ψ e
local notation "A₁" => atLevel (C) (A₀) (ν ψ) m
local notation "A₂" => atResidue (C) (A₀)
local notation "Δ" => geometricLayers (c₀) (A₁) (A₂)

local notation "H₀" => switched E p a hp good K χ lc ψ e m
local notation "ξ₀" => pulled p a χ ψ e
local notation "H₁" => MonoidHom.comp (H₀) (π s)
local notation "H₂" => RelativeTwist.rep (B) E p (ξ₀)

variable (q : Nat.Primes)
local notation "j" => Prime.loc NorthBridge.point s q
local notation "ξ" => localChar p a (η₀) q
local notation "U" => RelativeTwist.action (B) (Curve.localAction E q) (ξ)
local notation "ι₀" => localization E p a q s
local notation "μ" => MonoidHom.comp (H₀) (j)

local notation "i₀" => towerEmbedding E p a hp good K χ lc ψ e m q
variable (lcψ : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g)))

theorem fixed_char (h : ∀ g, ν ψ ((j) g) = 1) :
    (ξ) = localChar p a χ q := by
  apply AddMonoidHom.ext
  intro g
  change total χ ψ e (.ofMul ((j) g.toMul)) = χ (.ofMul ((j) g.toMul))
  simp only [Arithmetic.total_apply,(Arithmetic.unchanged ψ _).mp (h g.toMul),mul_zero,
    Finset.sum_const_zero,add_zero]

include lc lcψ in
theorem total_cont : LC₁ (𝓝) (fun g => (η₀) (.ofMul g)) := by
  intro g
  have h : ∀ᶠ y in 𝓝 g, ∀ i, ψ i (.ofMul y) = ψ i (.ofMul g) :=
    eventually_all.mpr fun i => lcψ i g
  filter_upwards [lc g,h] with y hy he
  simp only [Arithmetic.total_apply,hy,he]

include lcψ in
theorem quiet_vanish (odd : 2 < p.val) (quiet : Quiet E p q) (x : H1 (μ) (𝓝)) :
    x = 0 := by
  have h : Subsingleton (ResidualRows.PlaceH1
      ((Frame.action (A₀) (C).ρ).comp (j)) (𝓝)) := by
    rw [local_rep]
    exact quiet_classes E p odd quiet
  exact TowerTests.all_zero (c₀) (A₁) (A₂) (character (C).root e)
    (character_low (C).root rfl e) (j) (Signed.switch_lc ψ lcψ)
    (fun _ => (Prime.continuous_loc NorthBridge.point s q).continuousAt)
    (PadicChart.Twist.compact (North.GLoc q)) h x

include lcψ in
theorem quiet_principal (odd : 2 < p.val) (quiet : Quiet E p q)
    (P₀ : Submodule K.A (H1 (μ) (𝓝))) (z : cycles (μ) (𝓝)) :
    (boundaries _ _).mkQ z ∈ P₀ ↔
      Principal (U) (fun g => (ι₀) (z.val g).val) :=
  TowerTests.all_test (U) (i₀).i (i₀).act
    (quiet_vanish E p a hp good K χ lc ψ e m q lcψ odd quiet) P₀ z

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.quiet_principal
