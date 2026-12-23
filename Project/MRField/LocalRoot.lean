import MRField.AtPlace
import MRField.Signature
import OAI.NumberTheory.Transcendence.Arith.CFT.Kummer

/-!
# The kernel of the power residue symbol

A trivial Frobenius reading and trivial inertia force the chosen root
to lie in the completion.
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

theorem root_in (hζ : IsPrimitiveRoot ζ n) (a : Lˣ)
    (h : ∀ i : localGal L ι, Kummer.symbol hζ a (resK L ι i) = 1) :
    ∃ y, y^n = (fin (finPlace L ι)).algebraUnits a := by
  have hr : ι (Kummer.root n a) ∈ localField L ι := by
    apply (mem_localField L ι).mpr
    intro g hg
    rw [← resQ_apply]
    exact congrArg ι ((div_eq_one_iff_eq (root_ne a)).mp (h ⟨g,hg⟩))
  let y : (fin (finPlace L ι)).Completion := (Local.completionEquiv L ι).symm ⟨ι (Kummer.root n a),hr⟩
  have hy : localMap L ι y = ι (Kummer.root n a) :=
    congrArg Subtype.val ((Local.completionEquiv L ι).apply_symm_apply _)
  have hn : y ≠ 0 := fun he => (map_ne_zero ι).mpr (root_ne a)
    (hy.symm.trans ((congrArg (localMap L ι) he).trans (map_zero _)))
  refine ⟨Units.mk0 y hn,Units.ext ((localMap L ι).injective ?_)⟩
  rw [Units.val_pow_eq_pow_val,Units.val_mk0,map_pow,hy,← map_pow,root_pow,
    coe_algebraUnits,localMap_algebra]

theorem detects (hζ : IsPrimitiveRoot ζ n) (hn : ¬ p ∣ n)
    (hf : IsGeoFrobK L ι σ) (a : Lˣ)
    (ha : Ray.isUnitAt (finPlace L ι) a) :
    Kummer.symbol hζ a σ = 1 ↔ ∃ y, y^n = (fin (finPlace L ι)).algebraUnits a := by
  constructor
  · intro hs
    have hi : (n:ℤ) ∣ (finPlace L ι).ord ((fin (finPlace L ι)).algebraUnits a) := by
      have h₀ : (finPlace L ι).ord ((fin (finPlace L ι)).algebraUnits a) = 0 :=
        Idele.mem_subgroup_ord.mpr ha
      rw [h₀]
      exact dvd_zero _
    have ht := hf.range_le (Kummer.symbol hζ a).ker
      (Subgroup.isClosed_of_isOpen _ (Kummer.symbol hζ a).isOpen_ker)
      (symbol_inertia ι hζ hn a hi) hs
    exact root_in hζ a fun i => ht ⟨i,rfl⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := (isGeoFrobK_iff ..).mp hf
    exact symbol_local ι hζ a i h

theorem geo {r : Nat.Primes} (hu : Frobenius.Clear L r) (v : ↥(ones L r)) :
    IsGeoFrobK L (Frobenius.choose v) (Frobenius.globalFrob hu v) := by
  let i := Frobenius.choose v
  have hv : finPlace L i ∈ ones L r := by rw [Frobenius.chosen]; exact v.prop
  let g := (exists_geoFrob r.val).choose
  have he : g ∈ localGal L i := by rw [Frobenius.local_top hu hv]; trivial
  have hr : resCard L i = r.val := by
    rw [resCard_eq_pow,resDeg_eq_f,(Frobenius.one_at _).mp hv,pow_one]
  exact (isGeoFrobK_iff ..).mpr ⟨⟨g,he⟩,by rw [hr]; exact (exists_geoFrob r.val).choose_spec,rfl⟩

end Symbols
end MRField
#print axioms MRField.Symbols.detects
