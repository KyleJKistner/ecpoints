import Bridge.PrimeColumnDrop
import Bridge.PrimeOldEndpoint

/-!
# Recovering an old column from the whole support

The first descent drops the excess quiet primes. The second drops
the new pair. At both stages the residual coefficients stay fixed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

open Selmer.ContinuousFibre
open Selmer.ResidualRows
open Selmer.Frobenius

open Selmer.LocalQuotient Selmer.ActionSwitch
open Selmer.KummerAction Selmer.OldPrimes
open ECPoints.Curve ECPoints.Global.NorthBridge
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open scoped ECPoints.Tate

namespace Prefix
open Selmer.ProjectiveTables Selmer.SwitchRing Selmer.SwitchRing.Frame Normalize Matrix

open Marked.FieldModel

variable {p : Nat.Primes} {s : Set Nat.Primes} {M : Marks s}



namespace Action

variable {t : Set Nat.Primes} {e : Embeddings} {A : Stage p M}
  {R d : Type} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  {ν : GKS (supQ s) →* Module.End (ZMod p) (Leaf p)}
  {μ : GKS (supQ t) →* Module.End (ZMod p) (Leaf p)}
  {L : Marks t} {σ : R →ₐ[ZMod p] ZMod p} (i : s ⊆ t)
  (G : Diagram (sites e L) μ (𝓝) (fun _ => 𝓝)) (eq : μ = ν.comp (project i))
  (B : Action e A (restrict e M L i G eq) σ)
  (inside : ∀ v : s, v.val ∉ A.earlier → G.pos (old i v) = Positive.silent _ _)
  (outside₀ : ∀ v : t, v.val ∉ s → G.pos v = Positive.silent _ _)

local notation "W" => restrict e M L i G eq
local notation "j₀" => Read.inc (ZMod p) R

include inside in
theorem inside_silent (v : s) (hv : v.val ∉ A.earlier) :
    (W).pos v = Positive.silent _ _ :=
  (Constants.restrict_silent e M L i G eq v).mpr (inside v hv)

abbrev between_lc := Constants.inflate_lc A.keep B.lc

abbrev between_fixed :=
  Constants.fixed_big e A.marks M A.keep (W) B.proj (j₀) rfl B.fix
    (inside_silent i G eq inside)

abbrev above_lc := Constants.inflate_lc i (between_lc i G eq B)

abbrev above_fixed :=
  Constants.fixed_big e M L i G eq (j₀) rfl (between_fixed i G eq B inside) outside₀

abbrev above := Constants.diagram G (j₀) (above_lc i G eq B)
  (above_fixed i G eq B inside outside₀)

variable (x : OldContinuous.Columns (above i G eq B inside outside₀) d)

abbrev between := Constants.drop e M L i G eq (j₀)
  (between_lc i G eq B) (between_fixed i G eq B inside) outside₀ x

def previous : OldContinuous.Columns B.diagram d :=
  Constants.drop e A.marks M A.keep (W) B.proj (j₀) B.lc B.fix
    (inside_silent i G eq inside) (between i G eq B inside outside₀ x)

theorem previous_global (g : GKS (supQ t)) (j : d) :
    (previous i G eq B inside outside₀ x).global (project A.keep (project i g)) j =
      x.global g j := by
  exact (Constants.drop_global e A.marks M A.keep (W) B.proj (j₀)
    B.lc B.fix (inside_silent i G eq inside) (between i G eq B inside outside₀ x)
    (project i g) j).trans (Constants.drop_global e M L i G eq (j₀)
      (between_lc i G eq B) (between_fixed i G eq B inside) outside₀ x g j)

end Action
end Prefix
end ECPoints.Global.Prime.Excision
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.previous_global
