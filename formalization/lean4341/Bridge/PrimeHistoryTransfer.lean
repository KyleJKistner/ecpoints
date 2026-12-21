import Bridge.PrimeHistoryColumns
import Bridge.PrimeHistoryUnique

/-!
# Old columns can be used for any diagram with the same local images
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.History
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}

open Selmer.Bar Selmer.Frobenius
open ECPoints.Global.NorthBridge
open ECPoints.Global.Prime.Excision.Marked Marked.FieldModel

open Selmer.ContinuousFibre

open Selmer.ResidualRows

variable {k W R V d : Type*} [Field k] [CommRing R]
  [AddCommGroup W] [Module k W] [AddCommGroup V] [Module R V]
  {M M' : Marks s}
  {α α' : GKS (supQ s) →* Module.End k W} {β β' : GKS (supQ s) →* Module.End R V}
  (F : Diagram (sites point M) α (𝓝) (fun _ => 𝓝))
  (G : Diagram (sites point M') α' (𝓝) (fun _ => 𝓝))
  (i : W →+ V) (hc : LC₁ (𝓝) β) (hc' : LC₁ (𝓝) β')
  (fixed : Constants.Fixed F i β) (fixed' : Constants.Fixed G i β')
  (short : ∀ v, (F.pos v).u2 = ⊥)
  (ha : α = α') (hb : β = β')
  (images : ∀ v : s, ∀ z : placeCycles (α.comp (loc point s v.val)) (𝓝),
    z.val ∈ localImage (F.pos v) → z.val ∈ localImage (G.pos v))

include short ha hb images in
theorem transfer (x : OldContinuous.Columns (Constants.diagram F i hc fixed) d) :
    ∃ y : OldContinuous.Columns (Constants.diagram G i hc' fixed') d,
      y.global = x.global := by
  subst α' β'
  apply (columns_iff _ _).mpr
  intro j
  have h := satisfied _ x j
  refine ⟨h.1,h.2.1,fun v => ?_⟩
  have t := extend_le (H := β.comp (loc point s v.val)) i (F.pos v) (G.pos v)
    (fixed v) (short v) (images v)
  exact (sup_le t le_sup_right) (h.2.2 v)

end ECPoints.Global.Prime.Excision.History
#print axioms ECPoints.Global.Prime.Excision.History.transfer
