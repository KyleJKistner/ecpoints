import MRField.Release.Bridge.ProcyclicRamCorrection
import MRField.Release.Bridge.ProcyclicIntegral

/-!
# The inertia coordinate is exactly the valuation modulo p

If a chosen root is fixed by a single inertia group, take the field
cut out by its stabilizer. The chosen place then has ramification
index one. Comparing valuations proves the converse to the elementary
unramifiedness test. A global uniformizer gives a nonzero reference
Kummer character on that inertia group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5100
namespace ECPoints.Global.Procyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Selmer.Primitive Selmer.Bar Relative
open scoped Topology

section Arbitrary
variable {K : Type} [Field K] [NumberField K]

theorem valuation_div (v : FinPlace K) (a b : Kˣ) :
    valuation v (a / b) = valuation v a - valuation v b := by
  rw [valuation,map_div,v.ord_div]; rfl

theorem valuation_zpow (v : FinPlace K) (a : Kˣ) (n : ℤ) :
    valuation v (a ^ n) = n * valuation v a := by
  rw [valuation,map_zpow,v.ord_zpow]; rfl

theorem valuation_exists (v : FinPlace K) (n : ℤ) : ∃ a : Kˣ, valuation v a = n := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_step_zpow (-n)
  have hn : x ≠ 0 := by
    intro e
    rw [e,map_zero] at hx
    exact (zpow_pos v.step_pos (-n)).ne hx
  exact ⟨Units.mk0 x hn,(valuation_iff ..).mpr hx⟩

def parameter (v : FinPlace K) : Kˣ := (valuation_exists v 1).choose

theorem valuation_parameter (v : FinPlace K) : valuation v (parameter v) = 1 :=
  (valuation_exists v 1).choose_spec

end Arbitrary

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  {ℓ : ℕ} [Fact ℓ.Prime]

theorem valuation_dvd_of_inertia {n : ℕ} (ι : qbar →+* Qpbar ℓ)
    {x : qbar} (hne : x ≠ 0) {a : Kˣ} (hx : x^n = inclQbar K a)
    (hi : inertiaAt K ι ≤ rootStabilizer K x) :
    (n : ℤ) ∣ valuation (finPlace K ι) a := by
  obtain ⟨L,hL,hKL,eq⟩ := exists_GKrel_eq (rootStabilizer K x) (rootStabilizer_open K x)
  obtain ⟨b,hb⟩ := unit_of_fixed_root hKL hne eq.le
  have e : (inclQbar L b)^n = inclQbar K a := by rw [hb,hx]
  have nr := (inertiaAt_le_GKrel_iff hKL ι).mp (hi.trans eq.ge)
  have h := valuation_pow (finPlace L ι) b n
  rw [power_in_extension hKL e,valuation_map,nr,comap_finPlace,Nat.cast_one,one_mul] at h
  exact ⟨_,h⟩

namespace Defect

/-- The local coordinate line has a fixed, nonzero generator. -/
def tame (p : ℕ) [Fact p.Prime] (v : FinPlace K) : GK K → ZMod p :=
  Kummer.cocycle p (parameter v)

theorem tame_nonzero (p : ℕ) [Fact p.Prime] (v : FinPlace K) :
    ∃ i ∈ inertiaGroup v, tame p v i ≠ 0 := by
  by_contra! h
  have fixed : inertiaAt K (pointAt v) ≤ rootStabilizer K
      (CFT.Kummer.root p (parameter v)) := by
    intro i hi
    have e := Kummer.char_eq p (parameter v) i
    rw [show Kummer.cocycle p (parameter v) i = 0 from h i hi,AddChar.map_zero_eq_one] at e
    exact (div_eq_one_iff_eq (CFT.Kummer.root_ne _)).mp e.symm
  have e := valuation_dvd_of_inertia (pointAt v) (CFT.Kummer.root_ne _)
    (CFT.Kummer.root_pow _) fixed
  rw [finPlace_pointAt,valuation_parameter] at e
  exact (Nat.Prime.not_dvd_one Fact.out : ¬p ∣ 1) (by exact_mod_cast e)

omit [NumberField K] in
theorem fixes_tate_root (p : ℕ) [Fact p.Prime] (g : GK K)
    (hg : tateLine K p g = 1) : g.val (tateRoot p) = tateRoot p := by
  change (modCyc p g.val).val = 1 at hg
  rw [gal_tateRoot,hg,tateChar_one]

theorem ratio_eq (g : GK K) (hg : tateLine K p g = 1) {x : qbarˣ}
    {a : Kˣ} (hx : (x ^ p).val = inclQbar K a) :
    rootChar p (Kummer.cocycle p a g) = spinK K g x / x := by
  rw [rootUnit_ratio]
  apply Units.ext
  rw [Units.val_div_eq_div_val,Units.val_div_eq_div_val]
  exact CFT.Kummer.ratio_eq (x := CFT.Kummer.root p a) (isPrimitiveRoot_tateRoot p) g.val.toRingEquiv.toRingHom
    (fixes_tate_root p g hg) x.ne_zero
    (by rw [CFT.Kummer.root_pow,← Units.val_pow_eq_pow_val,hx])

theorem cocycle_zpow (g : GK K) (hg : tateLine K p g = 1)
    (a : Kˣ) (n : ℤ) :
    Kummer.cocycle p (a^n) g = (n : ZMod p) * Kummer.cocycle p a g := by
  have e : ((rootUnit p a ^ n) ^ p).val = inclQbar K (a^n : Kˣ) := by
    rw [← zpow_natCast _ p, ← zpow_mul, mul_comm n, zpow_mul, zpow_natCast,
      Units.val_zpow_eq_zpow_val,rootUnit_pow,Units.val_zpow_eq_zpow_val,map_zpow₀]
  apply rootChar_inj p
  rw [ratio_eq g hg e,map_zpow,← div_zpow,← zsmul_eq_mul,AddChar.map_zsmul_eq_zpow,
    rootUnit_ratio]

theorem inertia_tate {v : FinPlace K} (hn : ¬v.resPrime.val ∣ p)
    {i : GK K} (hi : i ∈ inertiaGroup v) : tateLine K p i = 1 := by
  obtain ⟨g,hg,rfl⟩ := hi
  exact congrArg Units.val (modCyc_inertia (pointAt v) hg hn)

end Defect
end ECPoints.Global.Procyclic
#print axioms ECPoints.Global.Procyclic.valuation_dvd_of_inertia
#print axioms ECPoints.Global.Procyclic.Defect.tame_nonzero
