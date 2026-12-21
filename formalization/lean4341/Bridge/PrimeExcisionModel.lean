import Bridge.PrimeExcisionTrace
import Bridge.PrimeCoherent
import Selmer.MixedTraceResidualModel

/-!
# Normalization of the source model at the actual coherent trace

The chosen generator reads as one both in the integral data of
Prime.Presented and in the local scalar cohomology group. Exactness
on local scalar H² transfers this equality to all local families.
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


open Selmer.ContinuousFibre Selmer.ResidualRows
variable (e : Embeddings) {s : Set Nat.Primes} (M : Marks s) {p : Nat.Primes}
  (hp : p ∈ s) (odd : 2 < p.val) (v : s) (n : ℕ) [Fintype s]
  {B X Y : Type*} [CommRing B] [StarRing B] [Finite B]
  [StarRing (ZMod p)] [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module (ZMod p) Y]
  {μ : GKS (supQ s) →* Module.End B X} {ν : GKS (supQ s) →* Module.End (ZMod p) Y}
  {F : Diagram (sites e M) μ (𝓝) (fun _ => 𝓝)} {G : Diagram (sites e M) ν (𝓝) (fun _ => 𝓝)}
  {f : Translation.Form B X} {f₀ : Translation.Form (ZMod p) Y}
  {χ : GKS (supQ s) →* B} {ξ : GKS (supQ s) →* ZMod p}
  {q : X →+ Y} {hn : 0 < p.val ^ (n+1)} {φ : ZMod (p.val ^ (n+1)) →+* B}
  {red : Chart.Transition q f χ f₀ ξ μ ν}
  {charts : Chart.Family q (RingHom.ker red.ρ) f χ f₀ ξ F G}

variable (D : (Prime.normalized hp e M odd v n).Input hn φ red charts)

omit [Finite B] in
include D in
theorem actual_character : ξ = character hp :=
  MonoidHom.ext fun g => (D.residue_character g).symm.trans
    (reduce_power hp (red.ρ.comp φ) (Nat.succ_pos n) g)

theorem source_normalized (eq : ξ = character hp) :
    D.model.Normalized (shift e M (normalized e M hp odd) eq) := by
  subst ξ
  refine D.normalized_ofLocal (globalConditions hp) (localConditions e hp)
    (invariant e hp odd) (global_sum e hp odd) (scalar_exact e hp odd M)
    v (generator hp e M odd v n) ?_ ?_
  · rw [Prime.normalized_one,map_one,map_one]
  · refine Eq.trans ?_ (generator_one hp e M odd v n)
    apply congrArg (invariant e hp odd v)
    apply congrArg (localConditions e hp v).cls
    apply Subtype.ext
    funext g h
    exact DFunLike.congr_fun (show red.ρ.comp φ = Prime.residue p (n+1) (Nat.succ_pos n)
      from Subsingleton.elim _ _) ((generator hp e M odd v n).val g h)

end ECPoints.Global.Prime.Excision
#print axioms ECPoints.Global.Prime.Excision.source_normalized
#print axioms ECPoints.Global.Prime.Excision.actual_character
