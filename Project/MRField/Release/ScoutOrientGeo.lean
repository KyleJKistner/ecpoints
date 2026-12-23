import MRField.Release.ScoutMarkReading

/-!
# Untwist the order-n geometric Kummer reading

The character is evaluated at geometric Frobenius. The Tate label
obtained from arithmetic Frobenius is therefore the inverse reading.
Only the upper field needs to contain the roots of unity.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 6800
namespace MRScout.Orient
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.LocalCyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Function Filter Topology
open Multiplicative
open scoped Classical
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] {p ℓ : ℕ}
    [Fact p.Prime] [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "G" => localGal K ι
local notation "π" => resK K ι
local notation "R" => resCard K ι
local notation "Q" => Qpbar ℓ
local notation "V" => finPlace K ι
local notation "χ" => MonoidHom.comp (tateLine K p) (resK K ι)
local notation "C" => completionConditions (K := K) (p := p) ι
variable {n j : ℕ} [NeZero n]

theorem residue (a : Kˣ) (ha : ‖ι (inclQbar K a)‖ = 1) {g : G}
    (geo : IsGeoFrob g.val R) (hj : n*j+1 = R) :
    ‖ι (inclQbar K a)^j - ι (tateChar n (ECPoints.Global.Kummer.cocycle n a (π g⁻¹)))‖ < 1 := by
  let x := ι (Arith.CFT.Kummer.root n a)
  have hx : x^n = ι (inclQbar K a) := by
    unfold x
    rw [← map_pow,Arith.CFT.Kummer.root_pow]
  have h1 : ‖x‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg x) (NeZero.ne n)).mp
      (by rw [← norm_pow,hx,ha])
  have h0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [h1];exact one_ne_zero)
  have e := geo (g.val⁻¹ x) (by rw [norm_gqp_apply,h1])
  rw [show g.val (g.val⁻¹ x) = x from g.val.apply_symm_apply x,← hj,pow_succ,pow_mul,hx] at e
  rw [ECPoints.Global.Kummer.char_local,← mul_one ‖_ - _‖,← h1,← norm_mul,sub_mul]
  change ‖ι (inclQbar K a)^j * x - g.val⁻¹ x / x * x‖ < ‖x‖
  rw [h1,div_mul_cancel₀ _ h0]
  exact e

open Arith.CFT.Kummer

variable {ζ : L} (hζ : IsPrimitiveRoot ζ n) (i : K →+* L)
    (σ : GK L)

def reading : Kˣ →* qbar :=
  (CFT.Char.eval σ).comp ((Arith.CFT.Kummer.symbol hζ).comp (Units.map i.toMonoidHom))

theorem label (hi : ∀ x, inclQbar L (i x) = inclQbar K x)
    (geo : IsGeoFrobK L ι σ) (same : resCard L ι = R) (hj : n*j+1 = R)
    (a : Kˣ) (ha : (V).abv a = 1) :
    ∃ s : ZMod n, (reading hζ i σ a)⁻¹ = tateChar n s ∧
      ‖ι (inclQbar K a)^j - ι (tateChar n s)‖ < 1 := by
  obtain ⟨g,hg,rfl⟩ := (isGeoFrobK_iff ..).mp geo
  let x := Units.map i.toMonoidHom a
  have hx : inclQbar L x = inclQbar K a := hi a
  have hu : ‖ι (inclQbar L x)‖ = 1 := by rw [hx];rwa [abv_finPlace] at ha
  let s := ECPoints.Global.Kummer.cocycle n x (resK L ι g⁻¹)
  refine ⟨s,?_,?_⟩
  · change (Arith.CFT.Kummer.symbol hζ x (resK L ι g))⁻¹ = _
    have e := ECPoints.Global.Kummer.char_eq n x (resK L ι g⁻¹)
    rw [show tateChar n s = Arith.CFT.Kummer.symbol hζ x (resK L ι g⁻¹) from e,map_inv]
    simpa only [Units.val_inv_eq_inv_val,CFT.Char.coe_toUnits] using
      congrArg Units.val (map_inv (Arith.CFT.Kummer.symbol hζ x).toUnits (resK L ι g)).symm
  · rw [← hx]
    exact residue ι x hu hg (hj.trans same.symm)

end MRScout.Orient
#print axioms MRScout.Orient.residue
#print axioms MRScout.Orient.label
