import MRField.Release.ScoutUnitClass

/-!
# Direct scalar reciprocity for a p-power cocycle

The residual comparison is required only at the finitely many named
places. Elsewhere a primitive in units suffices. It is enough to work at
one embedding per place. The conclusion uses the existing invariant.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 5700
namespace MRScout.UnitGlobal
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic.Relative
open MRScout.MulBar MRScout.UnitLocal Selmer Selmer.Primitive Selmer.Bar Function Filter Topology
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
local notation "G" => GK K
local notation "σ" => spinK K
local notation "χ" => tateLine K p
open Selmer.ScalarRealization ECPoints.Global.Cyclic
variable (S : Set (FinPlace K))

abbrev Terms (p : ℕ) [Fact p.Prime] :=
  ∀ v : S, cycles ((tateLine K p).comp (resK K (pointAt v.val))) (𝓝)

def score (odd : 2 < p) (w : Terms S p) (v : S) : ZMod p :=
  invariant (pointAt v.val) (completionConditions (K := K) _) odd
    ((completionConditions (K := K) _).cls (w v))

theorem realize (odd : 2 < p) (m : ℕ) (z : G → G → qbarˣ)
    (h : LC₂ (𝓝) z) (hz : Cycle σ z) (kill : ∀ i j, z i j ^ (p^m) = 1)
    (w : Terms S p)
    (atS : ∀ v : S, compares (pointAt v.val) z (w v).val)
    (off : ∀ v ∉ S, trivialAt (pointAt v) z) :
    ∃ u : (absoluteConditions K p).H2, Supported S u ∧
      ∀ v : S, restrictAt K p (pointAt v.val) u =
        (completionConditions (K := K) _).cls (w v) := by
  have loc : everywhere (fun i j => z i j ^ p) := by
    intro v
    by_cases hv : v ∈ S
    · exact kills _ (atS ⟨v,hv⟩)
    · exact pow_at _ (off v hv) p
  obtain ⟨y,b,ly,cy,lb,e⟩ := collapse odd m z h hz kill loc
  let t : cycles χ (𝓝) := ⟨y,mem_cycles.mpr ⟨ly,cy⟩⟩
  refine ⟨(absoluteConditions K p).cls t,?_,fun v => equality _ t (w v) b lb e (atS v)⟩
  intro ℓ hℓ ι hi
  apply (restrict_zero ι t).mpr
  apply Procyclic.solvable_of_pointAt ly cy ι
  apply (restrict_zero _ t).mp
  let j := pointAt (finPlace K ι)
  exact (equality j t 0 b lb e ((compare_zero (p := p) j z).mpr
    (off (finPlace K ι) hi))).trans (map_zero _)

theorem sum [Fintype S] (odd : 2 < p) (m : ℕ) (z : G → G → qbarˣ)
    (h : LC₂ (𝓝) z) (hz : Cycle σ z) (kill : ∀ i j, z i j ^ (p^m) = 1)
    (w : Terms S p)
    (atS : ∀ v : S, compares (pointAt v.val) z (w v).val)
    (off : ∀ v ∉ S, trivialAt (pointAt v) z) :
    ∑ v : S, score S odd w v = 0 := by
  obtain ⟨u,hu,he⟩ := realize S odd m z h hz kill w atS off
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (absolute_sum S odd u hu)
  exact congrArg (invariant (pointAt v.val) (completionConditions (K := K) _) odd) (he v).symm

end MRScout.UnitGlobal
#print axioms MRScout.UnitGlobal.realize
#print axioms MRScout.UnitGlobal.sum
