import MRField.Release.ScoutOrientCharacter
import MRField.Release.ScoutOrientPower

/-!
# Convert a marked, single-place factor to the arithmetic sign convention

All data before the conversion are multiplicative. The order of the
local restriction, the Hecke support and the Frobenius labeling are
the hypotheses carried by a split marked option.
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

structure Single (K : IntermediateField ℚ ℂ) [NumberField K] (p n : ℕ)
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) where
  quotient : ℕ
  prime_to : ¬ℓ ∣ p
  multiple : p ∣ n
  cardinal : n * quotient + 1 = resCard K ι
  factor : Hecke K
  exponent : factor ^ n = 1
  support : ∀ v, v ≠ finPlace K ι → factor.Unramified v
  local_order : orderOf (units (finPlace K ι) factor) = n

variable {ζ : L} (hζ : IsPrimitiveRoot ζ n) (i : K →+* L) (σ : GK L)

structure Marking (s : Single K p n ι) (hζ : IsPrimitiveRoot ζ n) (i : K →+* L)
    (σ : GK L) (b : (ZMod n)ˣ) : Prop where
  incl (x : K) : inclQbar L (i x) = inclQbar K x
  geo : IsGeoFrobK L ι σ
  same : resCard L ι = resCard K ι
  on_units (a : Kˣ) : (finPlace K ι).abv a = 1 →
    s.factor.component (.fin (finPlace K ι)) ((Place.fin (finPlace K ι)).algebraUnits a) =
      reading hζ i σ a ^ b.val.val

variable {ι hζ i σ} {s : Single K p n ι} {b : (ZMod n)ˣ}

namespace Marking
variable (m : Marking ι s hζ i σ b)

omit [Fact p.Prime] in
include m in
theorem residue : Mark.Label ι p n s.quotient (normal p b s.factor) := by
  intro x hx
  obtain ⟨t,ht,hres⟩ := label ι hζ i σ m.incl m.geo m.same s.cardinal x hx
  have pow : reading hζ i σ x ^ n = 1 := by
    let a := Units.map i.toMonoidHom x
    change Arith.CFT.Kummer.symbol hζ a σ ^ n = 1
    rw [← CFT.Char.pow_apply,Arith.CFT.Kummer.symbol_pow,CFT.Char.one_apply]
  refine ⟨t,?_,hres⟩
  rw [normal,Hecke.component_pow,CFT.Char.pow_apply,Hecke.component_inv,CFT.Char.inv_apply,
    Hecke.component_pow,CFT.Char.pow_apply,m.on_units x hx,unrotate b pow,ht,tateChar_pow_div s.multiple]

def data : Mark.Data K p ι where
  size := n
  quotient := s.quotient
  nonzero := NeZero.ne n
  prime_to := s.prime_to
  multiple := s.multiple
  cardinal := s.cardinal
  character := (recover _ (killed b s.multiple s.exponent)).choose
  lc := (recover _ (killed b s.multiple s.exponent)).choose_spec.choose
  hecke := normal p b s.factor
  match_char := (recover _ (killed b s.multiple s.exponent)).choose_spec.choose_spec
  away v hv := Orient.away b (s.support v hv)
  active := Orient.active ι b s.multiple s.exponent s.local_order
  residue := m.residue

end Marking
end MRScout.Orient
#print axioms MRScout.Orient.Marking.residue
#print axioms MRScout.Orient.Marking.data
