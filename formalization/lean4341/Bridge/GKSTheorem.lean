import Bridge.GKSCounts
import Bridge.ProcyclicCounts

/-!
# Global cohomology for a plane with prescribed positive conditions

All arithmetic inputs are supplied at the marked finite rational
support. In particular no cohomological dimension, Euler identity,
scalar reciprocity, localization, or compact-duality test remains.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 8500

namespace ECPoints.Global.Arithmetic
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP (Orbit)
open Function Module Procyclic SylowPower
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail ArithDual
open ScalarRealization
open Detection (pi fieldEquiv)
open scoped Topology
attribute [local instance] factInterp

variable {p : Nat.Primes}
  {s t : Set Nat.Primes}
local notation "k" => ZMod p
local notation "T" => supQ t
local notation "S" => supQ s
local notation "R" => GKS S
variable (hs : ∀ v ∉ supQ s, ¬v.resPrime.val ∣ p.val) (M : Marks (supQ s))
local notation "χ" => quotientTate S p hs

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  {μ : Representation (ZMod p) (GKS (supQ s)) V}
  (G : Diagram (sites M) μ (𝓝) (fun _ => 𝓝))
  [StarRing (ZMod p)] [TrivialStar (ZMod p)] {f : Translation.Form (ZMod p) V}
  (sim : ∀ g x y, f.pair (μ g x) (μ g y) = quotientTate (supQ s) p hs g * f.pair x y)
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V) (pair : ∀ x y, B x y = f.pair x y)
variable [Fintype (supQ s)]
  (odd : 2 < p.val) (dim : finrank (ZMod p) V = 2)
  (silent : ∀ x, (∀ g, μ g x = x) → x = 0)
  (dims : ∀ v, finrank (ZMod p) (HAt (sites M) μ (fun _ => 𝓝) v) ≤
    2 * finrank (ZMod p) (positiveAt G v))

theorem finite_support : s.Finite := by
  have fin : (supQ s).Finite := Set.toFinite _
  exact (fin.image FinPlace.botEquiv).subset fun q hq =>
    ⟨FinPlace.botEquiv.symm q,show FinPlace.botEquiv (FinPlace.botEquiv.symm q) ∈ s from
      by rwa [Equiv.apply_symm_apply],Equiv.apply_symm_apply _ _⟩

include pair dim silent dims in
theorem cohomology :
    Cohomology G sim (quotientConditions S hs) (localConditions S hs) (invariants s p hs odd) :=
  cohomology_of_counts hs M G sim B pair
    (Procyclic.Defect.scalarCounts_tate S hs odd (Set.toFinite _))
    odd finite_support dim silent dims

end ECPoints.Global.Arithmetic

#print axioms ECPoints.Global.Arithmetic.cohomology
