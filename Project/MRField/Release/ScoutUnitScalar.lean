import MRField.Release.ScoutUnitPoint
import MRField.Release.Bridge.AbsoluteScalar
import MRField.Release.Bridge.ProcyclicSupported

/-!
# The mod-p case of multiplicative local-global injectivity

The input consists of a genuine continuous cocycle and unrestricted
continuous primitives in the local unit groups, one per finite place.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 5700
namespace MRScout.UnitGlobal
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic.Relative
open MRScout.MulBar MRScout.UnitLocal Selmer Selmer.Primitive Selmer.Bar Function Filter Topology
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ}
local notation "G" => GK K
local notation "σ" => spinK K
local notation "χ" => tateLine K p

def everywhere (z : G → G → qbarˣ) : Prop :=
  ∀ v : FinPlace K, trivialAt (pointAt v) z

def trivial (z : G → G → qbarˣ) : Prop :=
  ∃ b : G → qbarˣ, IsLocallyConstant b ∧ d σ b = z

omit [NumberField K] in
theorem read [NeZero p] (z : G → G → qbarˣ) (lc : LC₂ (𝓝) z) (hz : Cycle σ z)
    (hp : ∀ g h, z g h ^ p = 1) :
    ∃ w : G → G → ZMod p, LC₂ (𝓝) w ∧ s2 χ w = 0 ∧ ∀ g h, rootChar p (w g h) = z g h := by
  choose w hw using fun g h => rootChar_exists (hp g h)
  refine ⟨w,?_,?_,hw⟩
  · intro g h
    obtain ⟨U,hU,V,hV,e⟩ := lc g h
    refine ⟨U,hU,V,hV,fun a ha b hb => rootChar_inj p ?_⟩
    rw [hw,hw,e _ ha _ hb]
  · funext g h k
    have e : χ g * w h k + w g (h*k) = w (g*h) k + w g h := by
      apply rootChar_inj p
      rw [AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,rootChar_spin,hw,hw,hw,hw,hz]
    change χ g * w h k - w (g*h) k + w g (h*k) - w g h = 0
    rw [sub_add_eq_add_sub,e,add_sub_cancel_left,sub_self]

variable [Fact p.Prime]

theorem residual (odd : 2 < p) (z : G → G → qbarˣ) (lc : LC₂ (𝓝) z)
    (hz : Cycle σ z) (hp : ∀ g h, z g h ^ p = 1) (local_eq : everywhere z) :
    trivial z := by
  obtain ⟨w,lw,cw,hw⟩ := read z lc hz hp
  have hloc : FiniteSplits χ w := by
    intro ℓ hℓ ι
    apply Procyclic.solvable_of_pointAt lw cw ι
    let u := pointAt (finPlace K ι)
    obtain ⟨a,la,ha⟩ := local_eq (finPlace K ι)
    exact primitive u (fun g h => w (resK K u g) (resK K u h)) a la
      (fun g h => by rw [hw,ha])
  obtain ⟨b,lb,hb⟩ := absolute_scalar odd (lc_tateLine K p) lw cw hloc
  refine ⟨fun g => rootChar p (b g), ((IsLocallyConstant.iff_eventually_eq _).mpr lb).comp _, ?_⟩
  funext g h
  rw [← hw,← hb,s1,AddChar.map_add_eq_mul,AddChar.map_sub_eq_div,rootChar_spin,d]

end MRScout.UnitGlobal
#print axioms MRScout.UnitGlobal.read
#print axioms MRScout.UnitGlobal.residual
