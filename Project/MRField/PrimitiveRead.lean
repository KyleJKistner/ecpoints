import MRField.LocalRoot
import MRField.ExtendReading

/-!
# Realizing the Kummer reading by an actual letter

At a degree-one prime a root in the upper completion descends by
the local norm. No arbitrary map between Galois groups is used.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Symbols
open Local Prime.PIT Place
open CFT.Kummer
variable {L : IntermediateField ℚ ℂ} [NumberField L] {p n : ℕ}
  [Fact p.Prime] [NeZero n] {ζ : L} {ι : qbar →+* Qpbar p} {σ : GK L}

open Ray
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
  {w : FinPlace L} {i : K →+* L}


theorem lift_power (hw : w.place.comap i = v.place) (a : Kˣ)
    (ha : v.place.algebraUnits a ∈ powers v.place.Completionˣ n) :
    ∃ y, y^n = w.place.algebraUnits (Units.map i.toMonoidHom a) := by
  obtain ⟨y,hy⟩ := ha
  change y^n = _ at hy
  exact ⟨mapUnits hw y,by rw [← map_pow,hy,mapUnits_algebraUnits]⟩

theorem lower_power (hw : w.place.comap i = v.place) (hd : w.deg = 1) (a : Kˣ)
    (ha : ∃ y, y^n = w.place.algebraUnits (Units.map i.toMonoidHom a)) :
    v.place.algebraUnits a ∈ powers v.place.Completionˣ n := by
  have he := Place.deg_eq hw
  have he' : w.place.relDeg i = 1 :=
    Nat.eq_one_of_dvd_one (dvd_of_mul_left_eq v.place.deg (he.symm.trans hd))
  obtain ⟨y,hy⟩ := ha
  refine ⟨normMap hw y,?_⟩
  change normMap hw y ^ n = _
  rw [← map_pow,hy,← mapUnits_algebraUnits hw,normMap_mapUnits,he',pow_one]

theorem unit_up (hw : w.place.comap i = v.place) (a : Kˣ) (ha : isUnitAt v a) :
    isUnitAt w (Units.map i.toMonoidHom a) := by
  have hu := (Place.mem_subgroup_fin _ _).mp ha
  change w.place.algebraUnits _ ∈ w.place.subgroup
  rw [← mapUnits_algebraUnits hw]
  exact (Place.mem_subgroup_fin _ _).mpr ((norm_mapUnits hw _).trans hu)

def evaluate (hζ : IsPrimitiveRoot ζ n) (i : K →+* L) (σ : GK L) : Kˣ →* qbar :=
  (Char.eval σ).comp ((Kummer.symbol hζ).comp (Units.map i.toMonoidHom))

theorem generator (hζ : IsPrimitiveRoot ζ n) (hn : ¬ p ∣ n)
    (hf : IsGeoFrobK L ι σ) (hd : (finPlace L ι).deg = 1)
    (hw : (finPlace L ι).place.comap i = v.place) :
    ∃ χ : Alphabet n v, χ.val.ker = modulus n v ∧
      ∀ (a : Kˣ) (ha : isUnitAt v a), χ.val ⟨Idele.diag a v.place,ha⟩ = evaluate hζ i σ a := by
  have hp : ∀ a : Kˣ, v.place.algebraUnits a ∈ powers v.place.Completionˣ n →
      evaluate hζ i σ a = 1 := by
    obtain ⟨g,_,rfl⟩ := (isGeoFrobK_iff ..).mp hf
    exact fun a ha => symbol_local ι hζ _ g (lift_power hw a ha)
  obtain ⟨χ,hχ⟩ := extend_reading _ (NeZero.ne n) _ hp
  refine ⟨χ,faithful (NeZero.ne n) _ ?_,hχ⟩
  intro a ha h
  rw [hχ] at h
  exact lower_power hw hd a ((detects hζ hn hf _ (unit_up hw a ha)).mp h)

end Symbols
end MRField
#print axioms MRField.Symbols.generator
