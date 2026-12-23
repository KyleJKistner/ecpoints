import MRField.Release.ScoutUnitHasse
import MRField.Release.Bridge.CyclicHyperplane

/-!
# Compare a multiplicative cocycle with local scalar representatives

All comparisons are made before taking a local invariant. A cochain in
local units is sufficient, with no bound on its order.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1620000
set_option maxRecDepth 5400
namespace MRScout.UnitLocal
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic.Relative
open MRScout.MulBar Selmer Selmer.Primitive Selmer.Bar Function Filter Topology
variable {K : IntermediateField ℚ ℂ} [NumberField K] {ℓ p : ℕ}
    [Fact ℓ.Prime] [Fact p.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "H" => localGal K ι
local notation "U" => (Qpbar ℓ)ˣ
local notation "π" => resK K ι
local notation "σ" => LocalCoh.Base.act (base K ι)
local notation "ψ" => MonoidHom.comp (tateLine K p) (resK K ι)
local notation "G" => GK K

open Selmer.ScalarRealization ECPoints.Global.Cyclic
local notation "C" => completionConditions (K := K) (p := p) ι

def compares (z : G → G → qbarˣ) (w : H → H → ZMod p) : Prop :=
  ∃ a : H → U, IsLocallyConstant a ∧ ∀ g h,
    d σ a g h = emb ι (z (π g) (π h)) / emb ι (rootChar p (w g h))

theorem compare_zero (z : G → G → qbarˣ) :
    compares ι z (fun _ _ => (0 : ZMod p)) ↔ trivialAt ι z := by
  simp only [compares,trivialAt,AddChar.map_zero_eq_one,map_one,div_one]

omit [Fact p.Prime] in
theorem kills {z : G → G → qbarˣ} {w : H → H → ZMod p} (h : compares ι z w) :
    trivialAt ι (fun i j => z i j ^ p) := by
  obtain ⟨a,la,ha⟩ := h
  refine ⟨fun i => a i ^ p,la.comp (· ^ p),fun g h => ?_⟩
  rw [d_pow,ha,div_pow,← map_pow _ (rootChar p _),rootChar_pow,map_one,div_one,map_pow]

theorem equality {z : G → G → qbarˣ} (u : cycles (tateLine K p) (𝓝))
    (w : cycles ψ (𝓝)) (b : G → qbarˣ) (lb : IsLocallyConstant b)
    (he : ∀ g h, rootChar p (u.val g h) = z g h / d (spinK K) b g h)
    (hw : compares ι z w.val) :
    restrictAt K p ι ((absoluteConditions K p).cls u) = (C).cls w := by
  let x := pull π (fun _ => (continuous_resK K ι).continuousAt) (tateLine K p) u
  change (C).cls x = (C).cls w
  rw [← sub_eq_zero,← map_sub,(C).cls_zero]
  obtain ⟨a,la,ha⟩ := hw
  obtain ⟨b',lb',hb'⟩ := UnitLocal.restrict ι b lb
  apply primitive ι (x - w).val (fun g => a g / b' g) (la.div lb')
  intro g h
  change d σ _ g h = emb ι (rootChar p (u.val (π g) (π h) - w.val g h))
  rw [d_div,ha,hb',AddChar.map_sub_eq_div,he,map_div,map_div,div_right_comm]

end MRScout.UnitLocal
#print axioms MRScout.UnitLocal.equality
#print axioms MRScout.UnitLocal.kills
