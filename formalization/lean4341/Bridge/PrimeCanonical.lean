import Bridge.PrimeTrace
import Bridge.PrimeReciprocity

/-!
# Scalar and mixed-trace package on rational prime sites

The groups are the Galois quotient unramified off the finite support
and the actual absolute local groups. No plane diagram or elliptic
curve hypothesis is needed to construct and normalize the trace.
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


theorem trace_injective (odd : 2 < p.val) :
    Injective (traceLocalization hp e M) := by
  intro x y h
  apply localization_bot odd (supQ s) (Detection.away hp)
  funext w
  obtain ⟨v,rfl⟩ := (Detection.primeSites e s).surjective w
  apply (Cyclic.coordinate (supQ s) (Detection.away hp) odd _).injective
  rw [← compatible e hp odd v x,← compatible e hp odd v y]
  exact congrArg (invariant e hp odd v) (congrFun h v)

theorem mixed_control (hr : 0 < r) (odd : 2 < p.val) :
    ArithInv.Control (A := (A₀)) (O := fun _ => 𝓝) θ (W) (H₀) (L₀) :=
  control hp e θ M hr (trace_injective hp e M odd)

variable [Fintype s]

theorem canonical_at (hr : 0 < r) (odd : 2 < p.val)
    (v : s) (z : MixedTrace.cycles ((W).comp ((A₀).loc v)) (𝓝))
    (one : invariant e hp odd v (((L₀) v).cls ⟨_,
      MixedTrace.reduce_cycle (A := (A₀)) (O := fun _ => 𝓝) θ (reduce_power hp θ hr) v z⟩) = 1) :
    ∃ T : MixedTrace.Data (A₀) (W) (𝓝) (fun _ => 𝓝),
      T.inv v z = 1 ∧
      (∀ U : MixedTrace.Data (A₀) (W) (𝓝) (fun _ => 𝓝), U.inv v z = 1 → U = T) ∧
      ArithInv.Matches (K := (L₀)) T (reduce_power hp θ hr) (invariant e hp odd) ∧
      ∀ w : s, Bijective (ArithInv.classInv T w) :=
  normalized_trace hp e θ M hr odd (trace_injective hp e M odd)
    (invariant e hp odd) (invariant_injective e hp odd)
    (global_sum e hp odd) (scalar_exact e hp odd M) v z one

theorem canonical_trace (hr : 0 < r) (odd : 2 < p.val) (v : s) :
    ∃ (z : MixedTrace.cycles ((W).comp ((A₀).loc v)) (𝓝))
      (T : MixedTrace.Data (A₀) (W) (𝓝) (fun _ => 𝓝)),
      T.inv v z = 1 ∧
      (∀ U : MixedTrace.Data (A₀) (W) (𝓝) (fun _ => 𝓝), U.inv v z = 1 → U = T) ∧
      ArithInv.Matches (K := (L₀)) T (reduce_power hp θ hr) (invariant e hp odd) ∧
      ∀ w : s, Bijective (ArithInv.classInv T w) := by
  obtain ⟨z,hz⟩ := has_normalizer hp e θ M hr v (invariant e hp odd v)
    (invariant_injective e hp odd v)
  exact ⟨z,canonical_at hp e θ M hr odd v z hz⟩

/-- The canonical residue hom for arbitrary positive precision. -/
def residue (p : Nat.Primes) (r : ℕ) (hr : 0 < r) : ZMod (p.val ^ r) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p.val hr.ne') _

theorem trace_exists (hr : 0 < r) (odd : 2 < p.val) (v : s) :
    ∃ (z : MixedTrace.cycles ((W).comp ((A₀).loc v)) (𝓝))
      (T : MixedTrace.Data (A₀) (W) (𝓝) (fun _ => 𝓝)),
      T.inv v z = 1 ∧
      (∀ U : MixedTrace.Data (A₀) (W) (𝓝) (fun _ => 𝓝), U.inv v z = 1 → U = T) ∧
      ArithInv.Matches (K := (L₀)) T (reduce_power hp (residue p r hr) hr) (invariant e hp odd) ∧
      ∀ w : s, Bijective (ArithInv.classInv T w) :=
  canonical_trace hp e (residue p r hr) M hr odd v

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.mixed_control
#print axioms ECPoints.Global.Prime.canonical_at
#print axioms ECPoints.Global.Prime.trace_exists
