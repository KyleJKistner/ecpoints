import MRField.Release.ScoutOrientReading

/-!
# Move a marking to the embedding giving the sampled conjugate

The Hecke factor stays fixed. Only the point above the place and its
geometric Frobenius change. This does not require a class function
hypothesis on any of the other coordinates of a sampled row.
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

def Single.move (s : Single K p n ι) (u : GK K) :
    Single K p n (ι.comp (u : GQ).toRingHom) where
  quotient := s.quotient
  prime_to := s.prime_to
  multiple := s.multiple
  cardinal := s.cardinal.trans (resCard_pre K ι u).symm
  factor := s.factor
  exponent := s.exponent
  support v hv := s.support v (fun e => hv (e.trans
    ((finPlace_eq_iff ..).mpr (samePlace_pre ι u))))
  local_order := by
    rw [← (finPlace_eq_iff ..).mpr (samePlace_pre ι u)]
    exact s.local_order

variable (m : Marking ι s hζ i σ b) (h : K ≤ L) (u : GK L)

omit [NumberField K] in
theorem conjugate (x : Kˣ) :
    reading hζ i (u⁻¹*σ*u) x = reading hζ i σ x := by
  let a := Arith.CFT.Kummer.symbol hζ (Units.map i.toMonoidHom x)
  change a (u⁻¹*σ*u) = a σ
  rw [map_mul,map_mul,mul_comm _ (a σ),mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]

omit [Fact p.Prime] in
include m in
theorem Marking.move :
    Marking (ι.comp (u : GQ).toRingHom)
      (s.move (Subgroup.inclusion (GK_antitone h) u)) hζ i (u⁻¹*σ*u) b := by
  refine ⟨m.incl,?_,?_,?_⟩
  · rw [isGeoFrobK_pre L ι u,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,
      mul_assoc,mul_inv_cancel,mul_one]
    exact m.geo
  · exact (resCard_pre L ι u).trans (m.same.trans
      (resCard_pre K ι (Subgroup.inclusion (GK_antitone h) u)).symm)
  · intro a ha
    have eq : finPlace K ι = finPlace K (ι.comp (u : GQ).toRingHom) :=
      (finPlace_eq_iff ..).mpr (samePlace_pre ι (Subgroup.inclusion (GK_antitone h) u))
    rw [← eq] at ha
    rw [← eq,conjugate]
    exact m.on_units a ha

end MRScout.Orient
#print axioms MRScout.Orient.Single.move
#print axioms MRScout.Orient.conjugate
#print axioms MRScout.Orient.Marking.move

