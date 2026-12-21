import Bridge.PrimeMarkedPlaces
import Bridge.PrimeOldOrigin

/-!
# Recording the old cochains and the entire marked field at once

The extra coordinate is a single canonical finite quotient. There is
no independent hypothesis about lifts of old cochains to a fixed
Galois field, or about the availability of auxiliary radicals.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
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

open Marked.FieldModel

variable (e : Embeddings) {s t : Set Nat.Primes} (M : Marks s) (L : Marks t)
  (i : s ⊆ t) {p : Nat.Primes} (hp : p ∈ s) (odd : 2 < p.val)
  {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
  {μ : GKS (supQ s) →* Module.End R V}
  (C : Diagram (sites e M) μ (𝓝) (fun _ => 𝓝))
  [Algebra (ZMod p) R] {χ : GKS (supQ s) →* R}
  (cyclo : ∀ g, χ g = algebraMap (ZMod p) R (character hp g))
  [StarRing R] {f : Translation.Form R V}
  [FiniteDimensional (ZMod p) R] (D : OldContinuous.Data C f χ)
  {ι : Type} (x : OldContinuous.Columns C ι)
  (prior : Finset t)
local notation "τ" => auxiliary L prior (i hp)
local notation "J" => joint e M i hp odd C cyclo D x τ

theorem joint_capture : (Marked.FieldModel.quotient (J).π).ker ≤ kernel p L prior := by
  apply captured_of_recover (i hp)
  intro g hg
  have h := (joint_table e M i hp odd C cyclo D x τ g).2.2.2.2
  rw [← h,hg,map_one]
  rfl

theorem joint_scale (g : GKS (supQ t)) :
    (J).descend.χ ((J).π g) = algebraMap (ZMod p) R (character (i hp) g) := by
  rw [(joint_table e M i hp odd C cyclo D x τ g).2.1,cyclo,← project_char i hp]
  rfl

variable [Finite t] [Fintype ι]
  (apart : ∀ v : prior, v.val ≠ L.q₀ ∧ v.val ≠ L.q₁)
  (split : ∀ v, selected L prior v → p.val ∣ v.val.val - 1)

include apart split in
theorem packet : Packet (J).π p L prior where
  onto := Recording.onto (J)
  lc := joint_lc e M i hp odd C cyclo D x τ (auxiliary_lc L prior (i hp))
  captured := joint_capture e M L i hp odd C cyclo D x prior
  apart := apart
  split := split

end ECPoints.Global.Prime.Excision

#print axioms ECPoints.Global.Prime.Excision.joint_capture
#print axioms ECPoints.Global.Prime.Excision.joint_scale
#print axioms ECPoints.Global.Prime.Excision.packet
