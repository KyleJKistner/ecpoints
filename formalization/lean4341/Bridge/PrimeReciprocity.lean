import Bridge.PrimeCoordinate
import Bridge.CyclicExact

/-!
# The arithmetic hyperplane in the actual rational local groups

The coordinates can now be used by the archive's exactness,
reciprocity and support arguments with the *same* embeddings.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7800

namespace ECPoints.Global.Prime
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open scoped Topology
attribute [local instance] factInterp

variable (e : Embeddings) {s : Set Nat.Primes} {p : Nat.Primes}
  [Fintype s] (hp : p ∈ s) (odd : 2 < p.val)
local notation "S" => supQ s
local notation "k" => ZMod p

theorem global_sum (a : (globalConditions hp).H2) :
    ∑ v : s, invariant e hp odd v (localization e hp v a) = 0 := by
  let := (Detection.support_finite Bottom (Set.toFinite s)).fintype
  exact (Finset.sum_congr rfl fun v _ => compatible e hp odd v a).trans
    ((Equiv.sum_comp (Detection.primeSites e s) (fun v =>
      Cyclic.coordinate S (Detection.away hp) odd v
        (tateLocalization S (Detection.away hp) a v))).trans
      (Cyclic.global_sum S (Detection.away hp) odd a))

theorem scalar_exact (M : Marks s) :
    ScalarRealization.Compact.Exact (globalConditions hp) (localConditions e hp)
      (A := sites e M) (fun v _ => (continuous_loc e s v.val).continuousAt)
      (invariant e hp odd) := by
  let := (Detection.support_finite Bottom (Set.toFinite s)).fintype
  intro y hy
  let E := Detection.primeSites e s
  let b : S → k := fun u => invariant e hp odd (E.symm u) (y (E.symm u))
  have h : ∑ v, b v = 0 :=
    (Equiv.sum_comp E.symm (fun v => invariant e hp odd v (y v))).trans hy
  obtain ⟨a,ha⟩ := (Cyclic.restricted_exact S (Detection.away hp) odd b).mpr h
  refine ⟨a,fun v => invariant_injective e hp odd v ?_⟩
  exact (compatible e hp odd v a).trans ((ha (E v)).trans
    (congrArg (fun w => invariant e hp odd w (y w)) (E.symm_apply_apply v)))

include hp odd in
theorem scalar_data (M : Marks s)
    (χ : GKS S →* k) (eq : χ = character hp) (H : Conditions χ (𝓝)) :
    ∃ (L : ∀ v, Conditions (χ.comp ((sites e M).loc v)) (𝓝))
      (I : ∀ v, (L v).H2 →ₗ[k] k),
      (∀ v, Injective (I v)) ∧
      ∀ a : H.H2, ∑ v, I v (ScalarRealization.res ((sites e M).loc v) H (L v)
        (fun _ => (continuous_loc e s v.val).continuousAt) a) = 0 := by
  subst χ
  exact ⟨localConditions e hp,invariant e hp odd,invariant_injective e hp odd,global_sum e hp odd⟩

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.global_sum
#print axioms ECPoints.Global.Prime.scalar_exact
#print axioms ECPoints.Global.Prime.scalar_data
