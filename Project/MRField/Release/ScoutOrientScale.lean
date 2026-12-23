import MRField.Release.ScoutOrientData

/-!
# The exponent on a marked geometric character in the arithmetic reading

The equality holds on the entire absolute group. Hence it can be used
even if the raw first digit has already been fixed by another construction.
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

variable {ι} {ζ : L} {hζ : IsPrimitiveRoot ζ n} {i : K →+* L} {σ : GK L}
    {s : Single K p n ι} {b : (ZMod n)ˣ}
namespace Marking
variable (m : Marking ι s hζ i σ b)
variable {y : GK K →* Multiplicative (ZMod p)} {hy : LC₁ (𝓝) y}
    (match_y : Match (galCharacter y hy) (s.factor ^ (n/p)))

include match_y in
theorem scale (g : GK K) :
    (y g).toAdd = -(b.val.val : ZMod p) * (m.data.character g).toAdd := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  have eq : galCharacter y hy = ((galCharacter m.data.character m.data.lc)^b.val.val)⁻¹ := by
    apply GalChar.injective_hecke
    rw [(match_iff ..).mp match_y,GalChar.hecke_inv,GalChar.hecke_pow,
      (match_iff ..).mp m.data.match_char]
    change s.factor ^ (n/p) = ((normal p b s.factor)^b.val.val)⁻¹
    rw [restore b _ s.exponent,inv_inv]
  apply injective_tateChar p
  rw [← galCharacter_apply y hy,eq,CFT.Char.inv_apply,CFT.Char.pow_apply,
    galCharacter_apply,neg_mul,← nsmul_eq_mul,AddChar.map_neg_eq_inv,AddChar.map_nsmul_eq_pow]

omit [NeZero n] in
theorem raw : ∃ (z : GK K →* Multiplicative (ZMod p)) (hz : LC₁ (𝓝) z),
    Match (galCharacter z hz) (s.factor ^ (n/p)) := by
  apply recover
  rw [← pow_mul,Nat.div_mul_cancel s.multiple,s.exponent]

end Marking
end MRScout.Orient
#print axioms MRScout.Orient.Marking.scale
#print axioms MRScout.Orient.Marking.raw

