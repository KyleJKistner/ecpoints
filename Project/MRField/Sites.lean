import MRField.MarkedPlace
import MRField.Independent
import OAI.NumberTheory.Transcendence.Arith.Place.LocalGlobal

/-!
# Constant multiplicity of the markings

An unramified degree-one prime of a Galois auxiliary field lies
above an absolute degree-one prime of K with exactly [L:K] lifts.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sites
open Local Prime.PIT Place Primes Finset Ray
variable {K : Type} [Field K] [NumberField K]
  {L : IntermediateField ℚ ℂ} [NumberField L] [Algebra K L] [IsGalois K L]
  {v : FinPlace K} {r : Nat.Primes} {w : FinPlace L}

def sites (K : Type) [Field K] [NumberField K]
    (L : IntermediateField ℚ ℂ) [NumberField L] [Algebra K L] (r : Nat.Primes) :=
  (pPlaces K r.val).filter (aboveOne (algebraMap K L))

omit [IsGalois K L] in
theorem mem : v ∈ sites K L r ↔ v.resPrime = r ∧ aboveOne (algebraMap K L) v := by
  rw [sites,mem_filter,mem_pPlaces]
  exact and_congr_left' ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

omit [IsGalois K L] in
theorem clean {L : IntermediateField ℚ ℂ} [NumberField L] (h : Frobenius.Clear L r)
    {w : FinPlace L} (hr : w.resPrime = r) : w.e = 1 := by
  subst r
  obtain ⟨ρ,hρ⟩ := exists_finPlace L w
  exact hρ ▸ (inertia_le_localGal_iff ..).mp (h ρ)

omit [IsGalois K L] in
theorem downstairs (hw : w ∈ ones L r) : w.comap (algebraMap K L) ∈ sites K L r := by
  obtain ⟨hr,hf⟩ := mem_filter.mp hw
  exact mem.mpr ⟨(FinPlace.resPrime_comap _ _).trans (Subtype.ext (mem_pPlaces.mp hr)),
    w,rfl,hf⟩

theorem upstairs (hv : v ∈ sites K L r) (hw : w.comap (algebraMap K L) = v) :
    w ∈ ones L r := by
  obtain ⟨hr,z,hz,hf⟩ := mem.mp hv
  obtain ⟨g,rfl⟩ := FinPlace.exists_smul (hz.trans hw.symm)
  refine mem_filter.mpr ⟨mem_pPlaces.mpr ?_,by rw [FinPlace.f_smul,hf]⟩
  exact congrArg Subtype.val ((FinPlace.resPrime_comap _ _).symm.trans ((congrArg FinPlace.resPrime hw).trans hr)) 

theorem size (h : Frobenius.Clear L r) (hv : v ∈ sites K L r) :
    Fintype.card (FinPlace.Above (algebraMap K L) v) = Module.finrank K L := by
  obtain ⟨hr,w,hw,hf⟩ := mem.mp hv
  have hr' : w.resPrime = r :=
    (FinPlace.resPrime_comap _ _).symm.trans ((congrArg FinPlace.resPrime hw).trans hr)
  have hd : w.place.deg = 1 := by rw [Place.deg_fin,FinPlace.deg,clean h hr',hf,one_mul]
  have h₁ : w.place.relDeg (algebraMap K L) = 1 :=
    Nat.eq_one_of_dvd_one (dvd_of_mul_left_eq _ ((Place.deg_eq (FinPlace.over hw)).symm.trans hd))
  simpa only [h₁,mul_one] using FinPlace.card_above_mul_relDeg hw

theorem fibre_card (h : Frobenius.Clear L r) (hv : v ∈ sites K L r) :
    ((ones L r).filter (fun w => w.comap (algebraMap K L) = v)).card =
      Module.finrank K L := by
  rw [← size h hv,← Fintype.card_coe]
  apply Fintype.card_congr
  exact ⟨fun a => ⟨a.val,(mem_filter.mp a.prop).2⟩,
    fun a => ⟨a.val,mem_filter.mpr ⟨upstairs hv a.prop,a.prop⟩⟩,fun _ => rfl,fun _ => rfl⟩

theorem down_sum (h : Frobenius.Clear L r) (F : FinPlace K → ℝ) :
    (∑ w ∈ ones L r, F (w.comap (algebraMap K L))) =
      Module.finrank K L * ∑ v ∈ sites K L r, F v := by
  rw [← sum_fiberwise_of_maps_to' (s := ones L r)
    (t := sites K L r) (g := fun w => w.comap (algebraMap K L))
    (fun w hw => downstairs hw) F,mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [sum_const,nsmul_eq_mul,fibre_card h hv]

end Sites
end MRField
