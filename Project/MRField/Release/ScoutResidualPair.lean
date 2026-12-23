import MRField.Release.ScoutResidualBilinear
import MRField.Release.ScoutResidualInv

/-!
# A common coordinate on every marked local cup

The coordinate is linear on all displayed functions. On cocycles its
zero test is exactly existence of a continuous primitive. It kills
the full space of local primal coboundaries.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Filter Topology Function Module
open scoped Classical

variable {B : IntermediateField ℚ ℂ} [NumberField B] {p : ℕ} [Fact p.Prime]
    {H : Type} [AddCommGroup H] [Module (ZMod p) H]
    (a : GK B →* H ≃ₗ[ZMod p] H)
local notation "k" => ZMod p
local notation "D" => Dual k H
local notation "χ₀" => tateLine B p
local notation "id₀" => MonoidHom.id (GK B)

variable (v : Point) (odd : 2 < p)
local notation "G" => localGal B (Sigma.snd v)
local notation "π₁" => resK B (Sigma.snd v)
local notation "C₀" => completionConditions (K := B) (p := p) (Sigma.snd v)
local notation "ψ" => MonoidHom.comp (tateLine B p) (resK B (Sigma.snd v))

def localPairing : (GK B → D) →ₗ[k] (G → H) →ₗ[k] k :=
  ((normalize B v odd).compRight k).comp (form π₁)

def cob (m : H) (g : G) := a (π₁ g) m - m

def localize (x : GK B → H) (g : G) := x (π₁ g)

variable {y : GK B → Dual (ZMod p) H} (hy : law (MonoidHom.id (GK B)) a y)

include hy in
theorem zero_pair {x : G → H} (hx : primal a π₁ x) :
    localPairing v odd y x = 0 ↔
      ∃ b : G → k, LC₁ (𝓝) b ∧ s1 ψ b = product π₁ x y :=
  normalize_zero v odd (product_cycle a π₁ (continuous_resK B v.2) hx hy)

include hy in
theorem kills_cob (m : H) : localPairing v odd y (cob a v m) = 0 := by
  change normalize B v odd (product π₁ (fun g => a (π₁ g) m - m) y) = 0
  have eq := boundary_formula a π₁ hy m
  exact (congrArg (normalize B v odd) eq).trans (normalize_boundary v odd _
    ((IsLocallyConstant.iff_eventually_eq _).mp
      ((hy.1.comp_continuous (continuous_resK B v.2)).comp (fun f => f m))))

include hy in
theorem on_global {x : GK B → H} (hx : primal a id₀ x) :
    localPairing v odd y (localize v x) = evaluate v.2 odd (globalClass a hx hy) := by
  refine Eq.trans (congrArg (normalize B v odd) ?_)
    (normalize_at v odd (globalCycle a hx hy))
  funext i j
  change (y (π₁ (i*j)) - y (π₁ i)) (x (π₁ i)) =
    (y (π₁ i * π₁ j) - y (π₁ i)) (x (π₁ i))
  rw [map_mul]

end MRScout.Residual
#print axioms MRScout.Residual.localPairing
#print axioms MRScout.Residual.cob
#print axioms MRScout.Residual.localize
#print axioms MRScout.Residual.zero_pair
#print axioms MRScout.Residual.kills_cob
#print axioms MRScout.Residual.on_global
