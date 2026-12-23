import MRField.Release.ScoutMulBar
import MRField.Release.Bridge.TwoKummer

/-!
# A primitive in local units suffices at the residual level

Here the embedding of qbar is arbitrary. The coefficient prime and
the residue characteristic can be equal or different.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1560000
set_option maxRecDepth 5100
namespace MRScout.UnitLocal
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic.Relative
open MRScout.MulBar Selmer Selmer.Primitive Selmer.Bar Function Filter Topology
variable (K : IntermediateField ℚ ℂ) [NumberField K] {ℓ p : ℕ}
    [Fact ℓ.Prime] [Fact p.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "H" => localGal K ι
local notation "U" => (Qpbar ℓ)ˣ
local notation "π" => resK K ι

def base : LocalCoh.Base ℓ H :=
  ⟨(localGal K ι).subtype,(isOpen_localGal K ι).isOpenEmbedding_subtypeVal⟩

def emb : qbarˣ →* U := Units.map ι.toMonoidHom

theorem faithful : Injective (emb ι) :=
  fun _ _ e => Units.ext (ι.injective (congrArg Units.val e))

theorem root_exists (x : U) (h : x ^ p = 1) :
    ∃ a, emb ι (rootChar p a) = x := by
  have e : x.val ^ p = 1 := by rw [← Units.val_pow_eq_pow_val,h];rfl
  obtain ⟨a,_,ha⟩ := ((isPrimitiveRoot_tateRoot p).map_of_injective ι.injective).eq_pow_of_pow_eq_one e
  refine ⟨(a : ZMod p),Units.ext ?_⟩
  change ι (tateChar p (a : ZMod p)) = x.val
  rw [tateChar_natCast,map_pow]
  exact ha

local notation "σ" => LocalCoh.Base.act (base K ι)

theorem move (g : H) (u : qbarˣ) :
    σ g (emb ι u) = emb ι (spinK K (π g) u) := by
  apply Units.ext
  change g.val (ι u.val) = ι ((resK K ι g).val u.val)
  rw [coe_resK,resQ_apply]

theorem restrict_d (b : GK K → qbarˣ) (g h : H) :
    emb ι (d (spinK K) b (π g) (π h)) =
      d σ (fun t => emb ι (b (π t))) g h := by
  rw [d,d,map_mul,map_div,move,map_mul]

theorem normalize (z : H → U) (lc : IsLocallyConstant z)
    (kill : ∀ g h, d σ z g h ^ p = 1) :
    ∃ c : H → U, IsLocallyConstant c ∧ (∀ g, c g ^ p = 1) ∧ d σ c = d σ z := by
  have eq (g h : H) : z (g*h) ^ p = σ g (z h ^ p) * z g ^ p := by
    have r := kill g h
    rw [← d_pow,d,div_mul_eq_mul_div,div_eq_one] at r
    exact r.symm
  obtain ⟨a,ha⟩ := (base K ι).h90 (x := fun t => z t ^ p) (lc.comp (· ^ p)) eq
  obtain ⟨u,hu⟩ := ECPoints.Local.FieldBase.surj_pow (p := p) (ℓ := ℓ) a
  change u ^ p = a at hu
  subst a
  let v (g : H) := σ g u / u
  have lv : IsLocallyConstant v := ((base K ι).lc_act u).div (IsLocallyConstant.const u)
  refine ⟨fun g => z g / v g, lc.div lv, ?_, ?_⟩
  · intro g
    dsimp only [v]
    rw [div_pow,div_pow,← map_pow,ha,div_self']
  · funext g h
    have e : d σ v g h = 1 := by
      simp only [d,v,map_div,map_mul,MulAut.mul_apply]
      rw [div_mul_eq_mul_div,div_mul_div_cancel,div_self']
    rw [d_div,e,div_one]

end MRScout.UnitLocal
#print axioms MRScout.UnitLocal.normalize
#print axioms MRScout.UnitLocal.restrict_d
