import Bridge.PowerOutside
import Bridge.PowerDiagram
import Bridge.PrimeBasis

/-!
# Intrinsic residual size and constancy over all labels

The residual Selmer group of the actual absolute primitive twist
is finite. Its arithmetic local tests are equal across all switch
labels. This applies to every exponent and every baseline character.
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

variable (M : Prime.Marks s)
local notation "B₀" => Prime.sites NorthBridge.point M
local notation "d₀" => multiplier E p a hp good K
local notation "X₀" => chart E p a hp good K χ lc
variable (quiet : Set s)
local notation "G₀" => diagram E p a hp good K χ lc M quiet
local notation "R₀" => chartResidual E p a hp good K χ lc M
local notation "F₀" => chartBase E p a hp good K χ lc M


open ECPoints.Curve ECPoints.Local.Points ECPoints.PadicChart
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open ResidualRows KummerControl
open scoped ECPoints.Tate
local notation "L" => Frame.action (A₀) K.C.ρ
local notation "ξ" => localChar p a χ
local notation "V" => RelativeTwist.kernel (pow_succ p.val a)

variable (odd : 2 < p.val) (hquiet : ∀ v ∈ quiet, Quiet E p v.val)

def residualEquiv : GlobalSelmer (G₀) ≃ₗ[ZMod p] tupleSel E p a (absolute p a χ) :=
  (conditionsEquiv E p (allowed_good E p hp good) M (localTest E p a χ) (G₀)
    (residual E p a hp good K χ)
    (realizes E p a hp good K χ lc M quiet odd hquiet)
    (outside_test E p a hp good K χ lc)).trans
    (LinearEquiv.ofEq _ _ (tupleSel_eq E p a χ).symm)

include hp good K lc M hquiet odd in
theorem finite_residual (hs : s.Finite) : Finite (tupleSel E p a (absolute p a χ)) := by
  have := Prime.selmer_finite point hp M (G₀) odd hs
  exact Finite.of_equiv (GlobalSelmer (G₀))
    (residualEquiv E p a hp good K χ lc M quiet odd hquiet).toEquiv

include hp good K lc hquiet odd in
theorem same_residual (β : Additive (GKS (supQ s)) →+ Fin (nS))
    (hb : LC₁ (𝓝) (fun g => β (.ofMul g)))
    (matchAt : ∀ v ∉ quiet, ∀ g, β (.ofMul ((B₀).loc v g)) =
      χ (.ofMul ((B₀).loc v g))) :
    tupleSel E p a (absolute p a β) = tupleSel E p a (absolute p a χ) := by
  rw [tupleSel_eq,tupleSel_eq]
  have hh : localTest E p a β = localTest E p a χ := by
    funext q
    by_cases h : q ∈ s
    · let v : s := ⟨q,h⟩
      by_cases hq : v ∈ quiet
      · have : Subsingleton (classesAt E p q) := quiet_classes E p odd (hquiet v hq)
        exact Subsingleton.elim _ _
      · have eq : localChar p a β q = localChar p a χ q :=
          AddMonoidHom.ext fun j => matchAt v hq j.toMul
        unfold localTest
        rw [eq]
    · rw [outside_test E p a hp good K β hb q h,outside_test E p a hp good K χ lc q h]
  rw [hh]

variable {ι : Type} [Fintype ι]
  (ψ : ι → Additive (GKS (supQ s)) →+ Fin (p.val^(a+1)))
  (lcψ : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g)))
  (fixed : ∀ v ∉ quiet, ∀ g, ν ψ ((Prime.sites NorthBridge.point M).loc v g) = 1)

include hp good K lc hquiet odd lcψ fixed in
theorem constant_residual (e : ι → Fin (nS)) :
    tupleSel E p a (pulled p a χ ψ e) = tupleSel E p a (absolute p a χ) := by
  refine same_residual E p a hp good K χ lc M quiet odd hquiet
    (total χ ψ e) (total_cont p a χ lc ψ e lcψ) ?_
  intro v hv g
  rw [Arithmetic.total_apply]
  have he := (Arithmetic.unchanged ψ _).mp (fixed v hv g)
  simp only [he,mul_zero,Finset.sum_const_zero,add_zero]

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.residualEquiv
#print axioms ECPoints.Global.NorthBridge.Higher.constant_residual
