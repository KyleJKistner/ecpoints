import MRField.Release.Bridge.LocalCyclicNorm

/-!
# The local norm criterion for the absolute scalar cup

The Kummer logarithm uses the specified embedding. Its product with the
ordinary character is an archive coboundary precisely for completed
norms, with no restriction on the place or roots of unity in the base.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000
namespace ECPoints.Global.LocalCyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open Selmer Selmer.Primitive Selmer.Bar Filter Topology Function
open Multiplicative
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p ℓ : ℕ}
  [Fact p.Prime] [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "G" => localGal K ι
local notation "k" => ZMod p
local notation "ψ" => MonoidHom.comp (tateLine K p) (resK K ι)

open Arith.CFT.Kummer
variable {L : IntermediateField ℚ ℂ} [NumberField L]
  (y : GK K →* Multiplicative (ZMod p)) (hy : LC₁ (𝓝) y)
  (hKL : K ≤ L) (hker : GKrel K L = y.ker)
local notation "Y" => MonoidHom.comp y (resK K ι)
local notation "v" => Place.fin (finPlace K ι)
local notation "w" => Place.fin (finPlace L ι)
local notation "B" => base K p ι
local notation "aboveK" => FinPlace.over (comap_finPlace ι hKL)

lemma unit_witness (a : (v).Completionˣ) (x : (Qpbar ℓ)ˣ)
    (hx : x.val^p = localMap K ι a.val) :
    ∃ z, (B).Wit z x := by
  apply ECPoints.Local.FieldBase.exists_wit
  change x^p ∈ (B).inc.range
  rw [Base.range_inc]
  intro g
  apply Units.ext
  rw [Base.act_val,Units.val_pow_eq_pow_val,hx]
  exact fix_localMap ι _ g.property

lemma normalize {x : (Qpbar ℓ)ˣ} (κ : G → k)
    (hκ : ∀ g, ι (tateChar p (κ g)) = g.val x.val / x.val)
    {z : Z (B).T} (hz : (B).Wit z x) :
    ∃ s : k, s ≠ 0 ∧ ∀ g, z.val g = s * κ g := by
  obtain ⟨s,hs,e⟩ := root_factor p ι
  refine ⟨s,hs,fun g => Base.inj_root ℓ p (Units.ext ?_)⟩
  rw [hz g,e,hκ,Units.val_div_eq_div_val]
  rfl

lemma cup_criterion {x : (Qpbar ℓ)ˣ} (κ : G → k)
    (hκ : ∀ g, ι (tateChar p (κ g)) = g.val x.val / x.val)
    {z : Z (B).T} (hz : (B).Wit z x) :
    (∃ b : G → k, LC₁ (𝓝) b ∧
      s1 ψ b = fun g j => κ g * (y (resK K ι j)).toAdd) ↔
      cup (B).T z (charCycle ι (Y) (local_lc ι y hy)) = 0 := by
  obtain ⟨s,hs,e⟩ := normalize ι κ hκ hz
  let u := s⁻¹ • z
  have hu (g : G) : u.val g = κ g := by
    change s⁻¹ * z.val g = _
    rw [e,inv_mul_cancel_left₀ hs]
  let c := charCycle ι (Y) (local_lc ι y hy)
  have iff : cup (B).T u c = 0 ↔ cup (B).T z c = 0 := by
    rw [show u = s⁻¹ • z from rfl,map_smul,LinearMap.smul_apply,
      smul_eq_zero,or_iff_right (inv_ne_zero hs)]
  refine Iff.trans ?_ iff
  rw [cup_zero]
  simp only [line_apply,smul_eq_mul,hu]
  constructor
  · rintro ⟨b,hb,db⟩
    refine ⟨b,(IsLocallyConstant.iff_eventually_eq _).mpr hb,fun g j => ?_⟩
    rw [mul_comm (c.val j)]
    exact congrFun (congrFun db g) j
  · rintro ⟨b,hb,db⟩
    refine ⟨b,(IsLocallyConstant.iff_eventually_eq _).mp hb,?_⟩
    funext g j
    rw [s1,db,mul_comm]
    rfl

include hker hy in
theorem local_norm_iff (a : (v).Completionˣ) (x : (Qpbar ℓ)ˣ)
    (hx : x.val^p = localMap K ι a.val) (κ : G → k)
    (hκ : ∀ g, ι (tateChar p (κ g)) = g.val x.val / x.val) :
    (∃ b : G → k, LC₁ (𝓝) b ∧
      s1 ψ b = fun g j => κ g * (y (resK K ι j)).toAdd) ↔
      a ∈ (Place.normMap aboveK).range := by
  by_cases hn : Y = 1
  · refine iff_of_true ⟨0,fun _ => Eventually.of_forall fun _ => rfl,?_⟩
      (norm_split ι y hKL hker hn a)
    funext g j
    have he : (y (resK K ι j)).toAdd = 0 := congrArg toAdd (DFunLike.congr_fun hn j)
    simp [s1,he]
  obtain ⟨z,hz⟩ := unit_witness (p := p) ι a x hx
  rw [cup_criterion ι y hy κ hκ hz,
    ECPoints.Local.FieldBase.null_iff _ _ (char_ne ι (Y) (local_lc ι y hy) hn) hz]
  have hv : x ^ p = embedUnit K ι a := Units.ext (by rw [Units.val_pow_eq_pow_val,hx]; rfl)
  rw [hv]
  exact isNorm_iff ι y hy hKL hker hn a

include hker hy in
theorem global_norm_iff (a : Kˣ) :
    (∃ b : G → k, LC₁ (𝓝) b ∧
      s1 ψ b = fun g j => Kummer.cocycle p a (resK K ι g) * (y (resK K ι j)).toAdd) ↔
      (v).algebraUnits a ∈ (Place.normMap aboveK).range := by
  let x := Units.mk0 (ι (root p a)) ((map_ne_zero _).mpr (root_ne a))
  refine local_norm_iff ι y hy hKL hker _ x ?_ _ (Kummer.char_local p a ι)
  change ι (root p a)^p = localMap K ι (algebraMap K _ a.val)
  rw [← map_pow,root_pow,localMap_algebra]

end ECPoints.Global.LocalCyclic
#print axioms ECPoints.Global.LocalCyclic.local_norm_iff
#print axioms ECPoints.Global.LocalCyclic.global_norm_iff
