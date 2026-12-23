import MRField.Release.ScoutMarkResidue

/-!
# A split prime needs only one residue reading

The local mod-p Tate line is trivial because the residue cardinality is
one mod p. A locally constant unramified cocycle on that line agrees
with the local Kummer cochain as soon as their Frobenius readings agree.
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
local notation "χ" => MonoidHom.comp (tateLine K p) (resK K ι)

theorem fixed (hn : ¬ℓ ∣ p) {j : ℕ} (hj : p*j+1 = R) (g : G) :
    tateLine K p (π g) = 1 := by
  obtain ⟨x,hx⟩ := exists_geoFrobAt K ι
  let t : G := ⟨x,hx.1⟩
  have lc : Continuous χ :=
    ((IsLocallyConstant.iff_eventually_eq _).mpr (lc_tateLine K p)).continuous.comp
      (continuous_resK K ι)
  have e : χ = 1 := by
    apply localGal_hom_ext lc continuous_const _ (g := t) hx.2
    · have h : (modCyc p (resQ ι x)).val * (R : ZMod p) = 1 := hx.2.modCyc_mul ι hn
      rw [← hj,Nat.cast_add,Nat.cast_one,Nat.cast_mul,ZMod.natCast_self,zero_mul,
        zero_add,mul_one] at h
      exact h
    · intro u hu
      exact congrArg Units.val (modCyc_inertia ι hu hn)
  exact DFunLike.congr_fun e g

theorem determine {b c : G → ZMod p}
    (lb : IsLocallyConstant b) (lc : IsLocallyConstant c)
    (hb : ∀ g h, b (g*h) = b g + b h) (hc : ∀ g h, c (g*h) = c g + c h)
    (hi : ∀ g : G, g.val ∈ Arith.Local.inertia ℓ → b g = c g)
    {t : G} (ht : IsGeoFrob t.val R) (he : b t⁻¹ = c t⁻¹) : b = c := by
  let B : G →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun g => ofAdd (b g)) (fun i j => congrArg ofAdd (hb i j))
  let C : G →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun g => ofAdd (c g)) (fun i j => congrArg ofAdd (hc i j))
  have e : B t⁻¹ = C t⁻¹ := congrArg ofAdd he
  rw [map_inv,map_inv,inv_inj] at e
  have eq : B = C := localGal_hom_ext (lb.comp ofAdd).continuous (lc.comp ofAdd).continuous
    (fun g hg => congrArg ofAdd (hi g hg)) ht e
  exact funext fun g => congrArg toAdd (DFunLike.congr_fun eq g)

theorem realize (hn : ¬ℓ ∣ p) {j : ℕ} (hj : p*j+1 = R)
    (a : Kˣ) (ha : ‖ι (inclQbar K a)‖ = 1)
    (b : G → ZMod p) (lb : LC₁ (𝓝) b) (cb : s1 χ b = 0)
    (ib : ∀ g : G, g.val ∈ Arith.Local.inertia ℓ → b g = 0)
    {t : G} (ht : IsGeoFrob t.val R)
    (hs : ‖ι (inclQbar K a) ^ j - ι (tateChar p (b t⁻¹))‖ < 1) :
    b = (globalCycle p ι a).val := by
  have first := fixed ι hn hj
  apply determine ι ((IsLocallyConstant.iff_eventually_eq _).mpr lb)
    (((IsLocallyConstant.iff_eventually_eq _).mpr (ECPoints.Global.Kummer.lc p a)).comp_continuous
      (continuous_resK K ι)) _ _ _ ht (read ι hn a ha ht _ hj hs).symm
  · intro g h
    have e := congrFun (congrFun cb g) h
    rw [s1,MonoidHom.comp_apply,first g,one_mul,Pi.zero_apply,Pi.zero_apply,
      sub_add_eq_add_sub,sub_eq_zero,add_comm] at e
    exact e.symm
  · intro g h
    have e := congrFun (congrFun (ECPoints.Global.Kummer.closed p a) (π g)) (π h)
    rw [s1,first g,one_mul,Pi.zero_apply,Pi.zero_apply,sub_add_eq_add_sub,sub_eq_zero,add_comm] at e
    change ECPoints.Global.Kummer.cocycle p a (π (g*h)) = _
    rw [map_mul]
    exact e.symm
  · intro g hg
    exact (ib g hg).trans (ECPoints.Global.Kummer.trivial_of_unit p a ι hn ha g hg).symm

end MRScout.Mark
#print axioms MRScout.Mark.fixed
#print axioms MRScout.Mark.realize

