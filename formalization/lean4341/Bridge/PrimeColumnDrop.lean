import Bridge.PrimeColumnFibre
import Bridge.PrimeFixedRestrict

/-!
# Removing quiet primes from specialized columns

This is a one-step result and can be applied repeatedly. The old
positive terms are the literal restrictions of the fixed residual
terms, extended to the new ring.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision.Constants
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

attribute [local instance] Site.grp Site.top Site.cont Site.sep
open Selmer.ContinuousFibre
open ECPoints.Curve ECPoints.Global.NorthBridge Selmer.ResidualRows
open Selmer.Frobenius DualNumber TrivSqZeroExt
open scoped Selmer.Pairing ECPoints.Tate

open Selmer.ProjectiveTables ScalarRealization.Compact
attribute [local instance] JetRing.finite TraceExtension.dual_finite



variable (e : Embeddings) {s t : Set Nat.Primes} (M : Marks s) (L : Marks t)
  (i : s ⊆ t) {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
  {μ : GKS (supQ s) →* Module.End k W}
  {ν : GKS (supQ t) →* Module.End k W}
  (G : Diagram (sites e L) ν (𝓝) (fun _ => 𝓝))
  (act : ν = μ.comp (project i))


variable {R V d : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {α : GKS (supQ s) →* Module.End R V} (a : W →+ V)
  (lc : LC₁ (𝓝) α)
  (fixed : Fixed (restrict e M L i G act) a α)
  (silent : ∀ v : t, v.val ∉ s → G.pos v = Positive.silent _ _)

include lc in
theorem inflate_lc : LC₁ (𝓝) (α.comp (project i)) :=
  pull_lc (π := project i) (projection_quotient (includePlaces i)).continuous lc

abbrev expanded := diagram G a (inflate_lc i lc)
  (fixed_big e M L i G act a rfl fixed silent)

theorem silent_above (v : t) (hv : v.val ∉ s) :
    ((expanded e M L i G act a lc fixed silent).pos v).u1 = ⊥ := by
  unfold expanded
  rw [Constants.silent G a _ _ v (silent v hv)]
  rfl

theorem retain_first (v : s) :
    ((expanded e M L i G act a lc fixed silent).pos (old i v)).u1 ≤
    ((diagram (restrict e M L i G act) a lc fixed).pos v).u1 := by
  change ConstantPositive.extend R (a.compLeft _) (G.pos (old i v)).u1 ≤
    ConstantPositive.extend R (a.compLeft _) ((restrict e M L i G act).pos v).u1
  rw [restrict_first]
  exact le_refl _

variable (x : OldContinuous.Columns (expanded e M L i G act a lc fixed silent) d)

def drop : OldContinuous.Columns (diagram (restrict e M L i G act) a lc fixed) d :=
  Specialize.descend e i x rfl (silent_above e M L i G act a lc fixed silent)
    _ (retain_first e M L i G act a lc fixed silent)

theorem drop_global (g : GKS (supQ t)) (j : d) :
    (drop e M L i G act a lc fixed silent x).global (project i g) j = x.global g j :=
  Specialize.descend_global e i x j rfl (silent_above e M L i G act a lc fixed silent)
    _ (retain_first e M L i G act a lc fixed silent) g

end ECPoints.Global.Prime.Excision.Constants
#print axioms ECPoints.Global.Prime.Excision.Constants.drop_global
