import MRField.Release.ScoutUnitOff

/-!
# Local errors with continuous primitives in the receiving field

The finite cup can be a local-only cochain. The second, residual error
can be supplied either with a primitive or as an unramified cocycle.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 6000
namespace MRScout.Site
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic.Relative ECPoints.Global.Procyclic
open MRScout.MulBar MRScout.UnitLocal Selmer Selmer.Primitive Selmer.Bar Function Filter Topology
variable (K : IntermediateField ℚ ℂ) [NumberField K] {ℓ p : ℕ}
    [Fact ℓ.Prime] [Fact p.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "H" => localGal K ι
local notation "U" => (Qpbar ℓ)ˣ
local notation "π" => resK K ι
local notation "σ" => LocalCoh.Base.act (base K ι)
local notation "ψ" => MonoidHom.comp (tateLine K p) (resK K ι)
local notation "G" => GK K

def clears (a : H → H → qbarˣ) : Prop :=
  ∃ v : H → U, IsLocallyConstant v ∧ ∀ g t, d σ v g t = emb ι (a g t)

def negligible (w : H → H → ZMod p) : Prop :=
  clears K ι (fun g t => rootChar p (w g t))

theorem vanishes (w : H → H → ZMod p) (lw : LC₂ (𝓝) w)
    (cw : Boundary.d₂ ψ w = 0) (hw : Factors₂ (localDegree K ι) w) :
    negligible K ι w := by
  have act : LC₁ (𝓝) ψ :=
    fun g => ((continuous_resK K ι).tendsto g).eventually (lc_tateLine K p (π g))
  obtain ⟨b,lb,hb,_⟩ := Procyclic.Cycle.numberField (scalar_cycle act lw cw) hw
  have lc : IsLocallyConstant b := (IsLocallyConstant.iff_eventually_eq _).mpr lb
  refine ⟨fun g => emb ι (rootChar p (b g)),lc.comp (fun a => emb ι (rootChar p a)),?_⟩
  intro g h
  have e : tateLine K p (π g) * b h - b (g*h) + b g = w g h := congrFun (congrFun hb g) h
  dsimp only
  rw [← e,AddChar.map_add_eq_mul,AddChar.map_sub_eq_div,rootChar_spin,d,map_mul,map_div,move]

omit [Fact p.Prime] in
theorem combine (a : H → H → qbarˣ) (v w : H → H → ZMod p) (z : G → G → qbarˣ)
    (ha : clears K ι a) (hv : negligible K ι v)
    (he : ∀ g t, z (π g) (π t) = a g t * rootChar p (v g t) * rootChar p (w g t)) :
    compares ι z w := by
  obtain ⟨u,lu,hu⟩ := ha
  obtain ⟨b,lb,hb⟩ := hv
  refine ⟨fun t => u t * b t,lu.mul lb,?_⟩
  intro g t
  rw [d_mul,hu,hb,he,map_mul,mul_div_cancel_right,map_mul]

theorem strip (z : G → G → qbarˣ) (b : G → G → ZMod p)
    (w X : H → H → ZMod p) (he : ∀ g t, b (π g) (π t) = X g t - w g t)
    (hx : compares ι z X) :
    compares ι (fun g t => z g t / rootChar p (b g t)) w := by
  obtain ⟨v,lv,hv⟩ := hx
  refine ⟨v,lv,?_⟩
  intro g t
  dsimp only
  rw [hv,he,AddChar.map_sub_eq_div,map_div,map_div,div_div_eq_mul_div,div_right_comm,
    mul_div_cancel_right]

end MRScout.Site
#print axioms MRScout.Site.vanishes
#print axioms MRScout.Site.combine
#print axioms MRScout.Site.strip

