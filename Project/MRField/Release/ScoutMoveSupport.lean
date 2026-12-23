import MRField.Release.ScoutBaseSpace
import MRField.Release.ScoutOrbitApply

/-!
# The fixed support can be chosen once

Include the original finite exceptional set, all ramified primes of
the splitting field, the prime p and a class-group clearing support.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh Arith.Idele
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Procyclic.Defect
open Selmer Selmer.Primitive Selmer.Bar Filter Topology Function Module
open Multiplicative NumberField
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {S U : Set (FinPlace K)} {s : Set Nat.Primes}
local notation "k" => ZMod p
local notation "π" => QuotientGroup.mk' (ramKernel U)
local notation "V" => Detection.support K s

variable {B : IntermediateField ℚ ℂ} [NumberField B] (h : B ≤ K)

variable (p) in
theorem prepare {E : Set (FinPlace B)} (he : E.Finite) :
    ∃ s : Set Nat.Primes, s.Finite ∧ (⟨p,Fact.out⟩ : Nat.Primes) ∈ s ∧
      E ⊆ Detection.support B s ∧ Clears K s ∧
      ∀ w ∉ Detection.support K s, w.relE (inc h) = 1 := by
  let S : Set (FinPlace K) := {w | w.relE (inc h) ≠ 1}
  have hS : S.Finite := FinPlace.eventually_relE (inc h)
  obtain ⟨t,ht,hp,incS,hc⟩ := clearing p hS
  refine ⟨t ∪ (FinPlace.resPrime '' E),ht.union (he.image _),Or.inl hp,
    fun v hv => Or.inr ⟨v,hv,rfl⟩,hc.mono Set.subset_union_left,fun w hw => ?_⟩
  by_contra bad
  exact hw (Or.inl (incS (show w ∈ S from bad)))

theorem below (v : FinPlace B) : (finPlace K (pointAt v)).comap (inc h) = v :=
  (comap_finPlace _ h).trans (finPlace_pointAt _)

theorem not_above (w : FinPlace K) {v : FinPlace B} (hw : w.comap (inc h) = v)
    (hv : v ∉ Detection.support B s) : w ∉ V := by
  change w.resPrime ∉ s
  rw [← FinPlace.resPrime_comap (inc h),hw]
  exact hv

theorem clear_of [Algebra B K] (alg : algebraMap B K = inc h)
    (nr : ∀ w ∉ V, w.relE (inc h) = 1)
    (P : Set (FinPlace B)) (v : FinPlace B) (hv : v ∉ Detection.support B s) (out : v ∉ P) :
    (finPlace K (pointAt v)).relE (inc h) = 1 ∧ finPlace K (pointAt v) ∉ support K s P := by
  have hn := not_above h _ (below h v) hv
  refine ⟨nr _ hn,fun e => ?_⟩
  have a := e.resolve_left hn
  change (finPlace K (pointAt v)).comap (algebraMap B K) ∈ P at a
  rw [alg,below] at a
  exact out a

end MRScout.Residual
#print axioms MRScout.Residual.prepare
#print axioms MRScout.Residual.below
#print axioms MRScout.Residual.not_above
#print axioms MRScout.Residual.clear_of
