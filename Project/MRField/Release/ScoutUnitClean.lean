import MRField.Release.ScoutUnitOff

/-!
# Upper-corner reciprocity with the unramified hypothesis as stated

A continuous multiplicative two-cocycle, killed by any p-power, is
compared at each selected place to a mod-p two-cocycle, up to a local
primitive in units. At every other finite place just the original
cocycle factors through degree. The old normalized coordinates sum to zero.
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

theorem sum_unramified [Fintype S] (odd : 2 < p) (m : ℕ) (z : G → G → qbarˣ)
    (h : LC₂ (𝓝) z) (hz : Cycle σ z) (kill : ∀ i j, z i j ^ (p^m) = 1)
    (w : Terms S p)
    (atS : ∀ v : S, compares (pointAt v.val) z (w v).val)
    (off : ∀ v ∉ S, unramified (pointAt v) z) :
    ∑ v : S, score S odd w v = 0 :=
  sum S odd m z h hz kill w atS (fun v hv => of_unramified _ z h hz kill (off v hv))

theorem two [Fintype S] (odd : 2 < p) (m : ℕ) (z : G → G → qbarˣ)
    (h : LC₂ (𝓝) z) (hz : Cycle σ z) (kill : ∀ i j, z i j ^ (p^m) = 1)
    (w : Terms S p)
    (atS : ∀ v : S, compares (pointAt v.val) z (w v).val)
    (off : ∀ v ∉ S, unramified (pointAt v) z)
    (v₀ v₁ : S) (hne : v₀ ≠ v₁)
    (zero : ∀ v, v ≠ v₀ → v ≠ v₁ → score S odd w v = 0) :
    score S odd w v₀ = -score S odd w v₁ := by
  classical
  have eq := sum_unramified S odd m z h hz kill w atS off
  have step : ∑ v ∈ ({v₀,v₁} : Finset S), score S odd w v = 0 := by
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ _) ?_) eq
    intro v _ hv
    exact zero v (fun e => hv (by simp [e])) (fun e => hv (by simp [e]))
  simpa only [Finset.sum_insert (show v₀ ∉ ({v₁} : Finset S) from by simp [hne]),
    Finset.sum_singleton,eq_neg_iff_add_eq_zero] using step

end MRScout.UnitGlobal
#print axioms MRScout.UnitGlobal.sum_unramified
#print axioms MRScout.UnitGlobal.two
