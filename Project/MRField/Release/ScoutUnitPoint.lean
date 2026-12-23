import MRField.Release.ScoutUnitLocal

/-!
# Descent from a local primitive to the existing scalar complex

Multiplicative triviality of a mod-p cochain implies its triviality
in the exact coordinates used by the old absolute reciprocity theorem.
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

theorem primitive (w : H → H → ZMod p) (z : H → U) (hz : IsLocallyConstant z)
    (e : ∀ g h, d σ z g h = emb ι (rootChar p (w g h))) :
    ∃ a : H → ZMod p, LC₁ (𝓝) a ∧ s1 ψ a = w := by
  obtain ⟨t,lt,ht,eq⟩ := normalize K ι z hz (p := p) (fun g h => by
    rw [e,← map_pow,rootChar_pow,map_one])
  choose a ha using fun g => root_exists ι _ (ht g)
  have inj := (faithful ι).comp (rootChar_inj p)
  refine ⟨a,fun g => ?_,?_⟩
  · filter_upwards [lt.eventually_eq g] with i hi
    exact inj ((ha i).trans (hi.trans (ha g).symm))
  · funext g h
    apply rootChar_inj p
    rw [s1,AddChar.map_add_eq_mul,AddChar.map_sub_eq_div,MonoidHom.comp_apply,rootChar_spin]
    exact (faithful ι) (by rw [map_mul,map_div,← move,ha,ha,ha,← e,← eq];rfl)

def trivialAt (w : G → G → qbarˣ) : Prop :=
  ∃ a : H → U, IsLocallyConstant a ∧
    ∀ g h, d σ a g h = emb ι (w (π g) (π h))

theorem restrict (b : G → qbarˣ) (hb : IsLocallyConstant b) : trivialAt ι (d (spinK K) b) :=
  ⟨fun g => emb ι (b (π g)), (hb.comp_continuous (continuous_resK K ι)).comp (emb ι),
    fun g h => (restrict_d K ι b g h).symm⟩

theorem div_at {x y : G → G → qbarˣ} (hx : trivialAt ι x) (hy : trivialAt ι y) :
    trivialAt ι (fun g h => x g h / y g h) := by
  obtain ⟨a,la,ha⟩ := hx
  obtain ⟨b,lb,hb⟩ := hy
  exact ⟨fun t => a t / b t,la.div lb,fun g h => by rw [d_div,ha,hb,map_div]⟩

theorem pow_at {z : G → G → qbarˣ} (hz : trivialAt ι z) (m : ℕ) :
    trivialAt ι (fun g h => z g h ^ m) := by
  obtain ⟨a,la,ha⟩ := hz
  exact ⟨fun t => a t ^ m,la.comp (· ^ m),fun g h => by rw [d_pow,ha,map_pow]⟩

end MRScout.UnitLocal
#print axioms MRScout.UnitLocal.primitive
#print axioms MRScout.UnitLocal.restrict
