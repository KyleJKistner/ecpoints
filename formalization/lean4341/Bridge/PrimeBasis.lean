import Bridge.PrimeTheorem

/-!
# Finiteness of the residual Selmer space for every diagram

The rank of the presentation can be taken to be the intrinsic dimension
of the given global Selmer group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ECPoints.Global.Prime
open OAI.NumberTheory.Transcendence Arith Arith.LocalCoh
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open Function Module Procyclic
open Selmer Primitive Boundary ResidualRows ContinuousFibre
open scoped Topology
attribute [local instance] factInterp
open Arithmetic (Bottom supQ)

variable (e : Embeddings) {p : Nat.Primes} {s : Set Nat.Primes} (hp : p ∈ s)
  (M : Marks s) {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  {μ : Representation (ZMod p) (GKS (supQ s)) V}
  (G : Diagram (sites e M) μ (𝓝) (fun _ => 𝓝))
  (odd : 2 < p.val) (hs : s.Finite)

include hp odd hs in
theorem selmer_finite : Finite (GlobalSelmer G) := by
  have C := Defect.scalarCounts_tate (supQ s) (Detection.away hp) odd
    (Detection.support_finite Bottom hs)
  have : Finite (placeCycles μ (𝓝)) := by
    rw [LocalCup.cycles_eq]
    exact C.finiteZ ((IsLocallyConstant.iff_eventually_eq _).mpr G.act)
  let f : selmerCycles G → placeCycles μ (𝓝) := fun z =>
    ⟨z.val,z.property.1,z.property.2.1⟩
  have : Finite (selmerCycles G) := Finite.of_injective f fun x y h =>
    Subtype.ext (congrArg (fun a : placeCycles μ (𝓝) => a.val) h)
  exact Finite.of_surjective (LinearMap.range (globalBoundary G)).mkQ
    (Submodule.mkQ_surjective _)

def basis : Basis (Fin (finrank (ZMod p) (GlobalSelmer G))) (ZMod p) (GlobalSelmer G) := by
  have := selmer_finite e hp M G odd hs
  exact Module.finBasis (ZMod p) (GlobalSelmer G)

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.selmer_finite
#print axioms ECPoints.Global.Prime.basis
