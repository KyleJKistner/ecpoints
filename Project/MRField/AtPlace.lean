import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import OAI.NumberTheory.Transcendence.Arith.Prime.PrimeIdeal

/-!
# Pointing primes of degree one in a relative extension

The local arguments extend the absolute base-field counting method of
OAI/NumberTheory/Transcendence/Arith/Prime/CyclicDensity.lean
(25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0).
A Galois closure over the rationals is unnecessary.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Frobenius
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Prime.PIT Local IntermediateField Finset
open scoped Classical
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {p : Nat.Primes} {G : Type} [Group G]

def Clear (K : IntermediateField ℚ ℂ) (p : Nat.Primes) :=
  ∀ ι : qbar →+* Qpbar p, inertia p.val ≤ localGal K ι

theorem clear_iff : Clear K p ↔ ¬ (p.val : ℤ) ∣ NumberField.discr K :=
  (not_dvd_discr_iff ..).symm

omit [NumberField L] [NumberField K] in
theorem Clear.below (hu : Clear L p) (h : K ≤ L) : Clear K p :=
  fun ι => (hu ι).trans (localGal_antitone ι h)

def choose (v : ↥(ones K p)) : qbar →+* Qpbar p :=
  (pPlace_surjective K p.val ⟨v.val,mem_pPlaces.mp (mem_filter.mp v.prop).1⟩).choose

theorem chosen (v : ↥(ones K p)) : finPlace K (choose v) = v.val :=
  congrArg Subtype.val
    (pPlace_surjective K p.val ⟨v.val,mem_pPlaces.mp (mem_filter.mp v.prop).1⟩).choose_spec

theorem one_at (ι : qbar →+* Qpbar p) : finPlace K ι ∈ ones K p ↔ (finPlace K ι).f = 1 := by
  simp [ones]

theorem local_top (hu : Clear K p) {ι : qbar →+* Qpbar p} (hv : finPlace K ι ∈ ones K p) :
    localGal K ι = ⊤ := by
  rw [← localField_eq_bot,localField_eq_bot_iff,FinPlace.deg,
    (inertia_le_localGal_iff ..).mp (hu ι),one_mul]
  exact (one_at _).mp hv

def globalFrob (hu : Clear K p) (v : ↥(ones K p)) : GK K :=
  ⟨resQ (choose v) (exists_geoFrob p.val).choose,(mem_localGal ..).mp
    (by rw [local_top hu (by rw [chosen]; exact v.prop)]; trivial)⟩

def above (L : IntermediateField ℚ ℂ) [NumberField L] (v : ↥(ones K p)) (σ : GK K) :=
  finPlace L ((choose v).comp (σ : GQ).toRingHom)

theorem below (h : K ≤ L) (v : ↥(ones K p)) (σ : GK K) :
    (above L v σ).comap (inclusion h).toRingHom = v.val := by
  rw [above,comap_finPlace]
  exact ((finPlace_eq_iff ..).mpr (samePlace_pre (choose v) σ)).symm.trans (chosen v)

theorem covers (h : K ≤ L) (w : FinPlace L) (hw : w ∈ ones L p) (v : ↥(ones K p))
    (he : w.comap (inclusion h).toRingHom = v.val) :
    ∃ σ : GK K, above L v σ = w := by
  obtain ⟨ι,hι⟩ := pPlace_surjective L p.val ⟨w,mem_pPlaces.mp (mem_filter.mp hw).1⟩
  have h' : finPlace L ι = w := congrArg Subtype.val hι
  have e : finPlace K (choose v) = finPlace K ι := by
    rw [chosen,← he,← h',comap_finPlace]
  obtain ⟨g,σ,hσ⟩ := samePlace_iff_orbit.mp ((finPlace_eq_iff ..).mp e)
  refine ⟨σ,Eq.trans ?_ h'⟩
  rw [← hσ]
  exact (finPlace_eq_iff ..).mpr (samePlace_post L _ g)

theorem same (hu : Clear L p) (v : ↥(ones K p)) (σ τ : GK K) (hs : above L v σ ∈ ones L p) :
    above L v σ = above L v τ ↔ ((σ⁻¹ * τ : GK K) : GQ) ∈ GK L := by
  have htop := local_top hu hs
  rw [mem_GK,above,above,finPlace_eq_iff]
  constructor
  · intro h x hx
    obtain ⟨g,hg⟩ := h.exists_post_eq
    have hg' : g ∈ localGal L ((choose v).comp (σ : GQ).toRingHom) := by
      rw [htop]
      trivial
    have he := hg x hx
    rw [← resQ_apply, (mem_GK L).mp ((mem_localGal ..).mp hg') x hx] at he
    change (σ : GQ).symm ((τ : GQ) x) = x
    rw [← show (σ : GQ) x = (τ : GQ) x from (choose v).injective he, AlgEquiv.symm_apply_apply]
  · intro h x hx
    change ‖choose v ((σ : GQ) x)‖ = ‖choose v ((τ : GQ) x)‖
    rw [← (σ : GQ).apply_symm_apply ((τ : GQ) x),
      show (σ : GQ).symm ((τ : GQ) x) = x from h x hx]

theorem enters (hu : Clear K p) (hu' : Clear L p) (v : ↥(ones K p)) (σ : GK K) :
    above L v σ ∈ ones L p ↔ ((σ⁻¹ * globalFrob hu v * σ : GK K) : GQ) ∈ GK L := by
  have hg : IsGeoFrob (exists_geoFrob p.val).choose p.val := (exists_geoFrob p.val).choose_spec
  have he := hg.pow_mem_iff (hu' ((choose v).comp (σ : GQ).toRingHom)) 1
  rw [pow_one,Nat.dvd_one,resDeg_eq_f,mem_localGal,resQ_pre] at he
  exact (one_at _).trans he.symm

end MRField.Frobenius
#print axioms MRField.Frobenius.enters
