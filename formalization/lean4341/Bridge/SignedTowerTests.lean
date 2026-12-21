import Bridge.TowerZero
import Bridge.ProcyclicPrimaryAction
import Bridge.ProcyclicPositive
import Bridge.NorthBasis

/-!
# The full local primary group in a signed specialization

The action on local geometric tuples uses the total character, including
the sign forced by the signed columns. At a quiet prime the entire first
cohomology group of the discrete divisible layer is zero.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7800
set_option synthInstance.maxHeartbeats 180000

namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.PadicChart
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Filter Topology Boundary ContinuousFibre Normalize

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
  (complete : Complete C.π) (χ : Additive (GKS (supQ s)) →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

local notation "D₀" => tateData E p hp good
local notation "P" => unramifiedPoints E s
local notation "D" => data E p hp good C complete χ lc
local notation "u" => frame E p hp good C complete χ lc
local notation "A₀" => matrix E p hp good C complete χ
local notation "ρ₀" => act E p hp good C complete χ lc
local notation "d₀" => multiplier E p hp good C complete
local notation "X₀" => chart E p hp good C complete χ lc


open Tower FibreSubgroup
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (ψ : ι → Additive (GKS (supQ s)) →+ Fin p.val)
  (m : ℕ) (e : ι → Fin p.val) (q : Nat.Primes)

local notation "c₀" => signedCompatible E p hp good C complete χ lc
local notation "Y₀" => signedGroup E p hp good C complete χ lc
local notation "A₁" => atLevel C (A₀) (ν ψ) m
local notation "A₂" => atResidue C (A₀)
local notation "H₀" => switched E p hp good C complete χ lc ψ e m
local notation "j" => Prime.loc NorthBridge.point s q
local notation "ξ" => localChar p (total χ ψ e) q
local notation "U" => Twist.localU E p q (ξ)
local notation "ι₀" => localMap E p q s


def towerEmbedding : Embedding ((H₀).comp (j)) (U) where
  i := (ι₀).comp (Y₀).subtype
  injective := (localMap_injective E p q s).comp Subtype.val_injective
  act := switched_local E p hp good C complete χ lc ψ e m q

omit [DecidableEq ι] in
theorem fixed_char (h : ∀ g, ν ψ ((j) g) = 1) :
    (ξ) = localChar p χ q := by
  apply AddMonoidHom.ext
  intro g
  change total χ ψ e (.ofMul ((j) g.toMul)) = χ (.ofMul ((j) g.toMul))
  simp only [total_apply,(unchanged ψ _).mp (h g.toMul),mul_zero,Finset.sum_const_zero,add_zero]

theorem quiet_vanish (lcψ : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g)))
    (odd : 2 < p.val) (quiet : Quiet E p q) (x : H1 ((H₀).comp (j)) (𝓝)) :
    x = 0 :=
  TowerTests.all_zero (c₀) (A₁) (A₂) (character C.root e) (character_low C.root rfl e)
    (j) (switch_lc ψ lcψ) (fun _ => (Prime.continuous_loc NorthBridge.point s q).continuousAt)
    (Twist.compact (North.GLoc q))
    (quiet_at E p hp good C ((D₀).coefficient C complete) χ odd quiet) x


theorem quiet_principal (lcψ : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g)))
    (odd : 2 < p.val) (quiet : Quiet E p q)
    (B : Submodule J (H1 ((H₀).comp (j)) (𝓝)))
    (z : cycles ((H₀).comp (j)) (𝓝)) :
    (boundaries _ _).mkQ z ∈ B ↔
      Principal (U) (fun g => (ι₀) (z.val g).val) :=
  let i := towerEmbedding E p hp good C complete χ lc ψ m e q
  TowerTests.all_test (U) i.i i.act
    (quiet_vanish E p hp good C complete χ lc ψ m e q lcψ odd quiet) B z

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.towerEmbedding
#print axioms ECPoints.Global.NorthBridge.Signed.fixed_char
#print axioms ECPoints.Global.NorthBridge.Signed.quiet_vanish
#print axioms ECPoints.Global.NorthBridge.Signed.quiet_principal
