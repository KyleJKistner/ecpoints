import Bridge.PrimeCanonical
import Selmer.ArithInvExact

/-!
# The product formula at every finite cyclotomic level

The obstruction to a global lift of local degree-two classes on the
restricted rational Galois group is precisely their sum of invariants.
The normalization and all local isomorphisms are obtained simultaneously.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800
namespace ECPoints.Global.Prime
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open Arithmetic (Bottom supQ)
open Procyclic Selmer Selmer.Primitive ScalarRealization ArithDual
open Function Filter Topology
attribute [local instance] factInterp

variable {s : Set Nat.Primes} {p : Nat.Primes} {r : ℕ} (hp : p ∈ s)
  (e : Embeddings) (θ : ZMod (p.val ^ r) →+* ZMod p)

variable (M : Marks s)

local notation "A₀" => sites e M
local notation "H₀" => globalConditions hp
local notation "L₀" => localConditions e hp
local notation "W" => powerCharacter hp r
local notation "X" => character hp



variable [Fintype s]

theorem integral_exact (hr : 0 < r) (odd : 2 < p.val) (v : s) :
    ∃ T : MixedTrace.Data (A₀) (W) (𝓝) (fun _ => 𝓝),
      ArithInv.Matches (K := (L₀)) T (reduce_power hp θ hr) (invariant e hp odd) ∧
      (∀ w : s, Bijective (ArithInv.classInv T w)) ∧
      ∀ x : ∀ w : s, ArithInv.H2 ((W).comp ((A₀).loc w)) (𝓝),
        (∑ w, ArithInv.classInv T w (x w) = 0) ↔
        ∃ y : ArithInv.H2 (W) (𝓝), ∀ w, ArithInv.restriction T.cont (W) w y = x w := by
  classical
  obtain ⟨z,one⟩ := has_normalizer hp e θ M hr v (invariant e hp odd v)
    (invariant_injective e hp odd v)
  obtain ⟨T,hT,_,agree,bij⟩ := canonical_at hp e θ M hr odd v z one
  have gen := (mixed_control hp e θ M hr odd).spans_at (step θ) (invariant e hp odd)
    (global_sum e hp odd) (scalar_exact e hp odd M)
    (scalar_CD (H₀) (bound_cd hp odd (Set.toFinite s))) v z one
  exact ⟨T,agree,bij,gen.exact T (MixedTrace.zmod (pow_pos p.property.pos r)) hT⟩

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.integral_exact
