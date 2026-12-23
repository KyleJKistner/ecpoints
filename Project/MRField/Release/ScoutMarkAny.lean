import MRField.Release.ScoutMatch
import MRField.Release.Bridge.ProcyclicSupport

/-!
# Evaluate at the actual prolongation of the marked prime

A single degree test on a finite set represents the whole global class
by a cup. Its invariant is then a valuation for every choice of embedding.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 5700
namespace MRScout.Mark
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.LocalCyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Function Filter Topology
open Multiplicative
open scoped Classical
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p ℓ : ℕ}
  [Fact p.Prime] [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "G" => localGal K ι
local notation "π" => resK K ι
local notation "R" => resCard K ι
local notation "Q" => Qpbar ℓ
local notation "V" => finPlace K ι

theorem finite (u : (absoluteConditions K p).H2) :
    {v : FinPlace K | restrictAt K p (pointAt v) u ≠ 0}.Finite :=
  finite_scalar_support (absoluteConditions K p) u (fun v => completionConditions (pointAt v))

theorem evaluate_at (odd : 2 < p) (u : (absoluteConditions K p).H2) :
    evaluate ι odd u = evaluate (pointAt V) odd u := by
  let S := insert V {v : FinPlace K | restrictAt K p (pointAt v) u ≠ 0}
  have hv : V ∈ S := Set.mem_insert _ _
  have hs : S.Finite := (finite u).insert _
  have supp : Supported S u := by
    obtain ⟨z,rfl⟩ := (absoluteConditions K p).cls_surjective u
    obtain ⟨hz,hd⟩ := mem_cycles.mp z.property
    intro q _ j hj
    apply (restrict_zero j z).mpr
    apply solvable_of_pointAt hz hd j
    apply (restrict_zero _ z).mp
    by_contra he
    exact hj (Set.mem_insert_of_mem _ he)
  obtain ⟨y,hy,sur,test⟩ := DegreeTest.exists_test odd hs
  obtain ⟨a,_,eq⟩ := represented y hy odd sur test u supp
  rw [eq,evaluate_cup y hy ι odd (test _ ι hv),
    evaluate_pointAt y hy odd test (⟨V,hv⟩ : S) a]

theorem same (odd : 2 < p) (u : (absoluteConditions K p).H2)
    {q : ℕ} [Fact q.Prime] (κ : qbar →+* Qpbar q) (h : finPlace K ι = finPlace K κ) :
    evaluate ι odd u = evaluate κ odd u := by
  rw [evaluate_at ι odd u,evaluate_at κ odd u,h]

end MRScout.Mark
#print axioms MRScout.Mark.finite
#print axioms MRScout.Mark.same

