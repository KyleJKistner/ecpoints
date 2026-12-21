import Bridge.ProcyclicSamplingRadical

/-!
# Galois realization of the relative recording group

For a global abelian character ξ we record its value along with the
class representatives and the linear action. We identify the actual
relative Galois group over the prescribed abelian base, with its action.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
variable {A B ι : Type*} [CommGroup A] [CommGroup B] (χ : GQ →* A)
local notation "L" => residual E p
local notation "V" => Leaf p


open IntermediateField Record.Kummer
open OAI.NumberTheory.RankCircuits

theorem relative_aut {A' : Type*} [Group A'] (χ : GQ →* A') {D : Type*} [Group D] (f : χ.ker →* D)
    (hχ : IsLocallyConstant χ)
    {M : IntermediateField ℚ QB} (h : cut χ ≤ M) [IsGalois ℚ M]
    (hk : ∀ g : χ.ker, f g = 1 ↔ g.val ∈ M.fixingSubgroup) :
    let _ := (inclusion h).toAlgebra
    ∃ e : f.range ≃* Gal(M/(cut χ)), ∀ (g : χ.ker) (x : M),
      (e (f.rangeRestrict g) x).val = g.val x.val := by
  let t := MulEquiv.subgroupCongr (cut_fixing χ hχ)
  let b := f.comp t.toMonoidHom
  have hr : f.range = b.range := by
    ext d
    refine ⟨?_,?_⟩
    · rintro ⟨g,rfl⟩
      exact ⟨t.symm g,congrArg f (t.apply_symm_apply _)⟩
    · rintro ⟨g,rfl⟩
      exact ⟨t g,rfl⟩
  have hb : b.ker = M.fixingSubgroup.subgroupOf (cut χ).fixingSubgroup := by
    ext g
    exact hk (t g)
  obtain ⟨e,he⟩ := image_aut h b hb
  refine ⟨(MulEquiv.subgroupCongr hr).trans e,?_⟩
  intro g x
  obtain ⟨u,rfl⟩ := t.surjective g
  exact he u x

variable (z : ι → Cycle E p) (ξ : GQ →* B)

abbrev exposure := fieldOf E p (χ.prod ξ) z
abbrev side := ξ.comp χ.ker.subtype

theorem exposure_le (hχ : IsLocallyConstant χ) : cut χ ≤ exposure E p χ z ξ := by
  apply (IntermediateField.le_iff_le (Record.π E p (χ.prod ξ) z).ker _).mpr
  rw [cut_fixing χ hχ]
  intro g hg
  have h := (recording_trivial E p (χ.prod ξ) z g).mp (MonoidHom.mem_ker.mp hg)
  exact MonoidHom.mem_ker.mpr (congrArg Prod.fst h.2.1)

theorem record_one (g : χ.ker) :
    record E p χ z (side χ ξ) g = 1 ↔ Record.π E p (χ.prod ξ) z g.val = 1 := by
  change (Record.π E p χ z g.val,ξ g.val) = (1,1) ↔ _
  rw [Prod.mk.injEq,recording_trivial,recording_trivial,
    MonoidHom.prod_apply,Prod.ext_iff]
  have h := MonoidHom.mem_ker.mp g.property
  simp only [h,Prod.fst_one,Prod.snd_one,true_and]
  tauto

variable [Fintype ι] (hχ : IsLocallyConstant χ) (hξ : IsLocallyConstant ξ)

include hχ hξ in
theorem exposure_aut :
    let _ := (inclusion (exposure_le E p χ z ξ hχ)).toAlgebra
    ∃ e : Recorded E p χ z (side χ ξ) ≃* Gal((exposure E p χ z ξ)/(cut χ)),
      ∀ (g : χ.ker) (x : exposure E p χ z ξ),
        (e (qmap E p χ z (side χ ξ) g) x).val = g.val x.val := by
  have hl : IsLocallyConstant (χ.prod ξ) := hχ.prodMk hξ
  let _ := (galois E p (χ.prod ξ) z hl).2
  apply relative_aut χ _ hχ (exposure_le E p χ z ξ hχ)
  intro g
  rw [exposure,fieldOf,cut_fixing _ (recording_lc _ _ _ _ hl), MonoidHom.mem_ker]
  exact record_one E p χ z ξ g


include hχ hξ in
theorem exposure_card :
    relativeFinrank (exposure_le E p χ z ξ hχ) = Nat.card (Recorded E p χ z (side χ ξ)) := by
  let _ := (inclusion (exposure_le E p χ z ξ hχ)).toAlgebra
  obtain ⟨_,_⟩ := galois_over E p (χ.prod ξ) z (hχ.prodMk hξ) (exposure_le E p χ z ξ hχ)
  obtain ⟨e,_⟩ := exposure_aut E p χ z ξ hχ hξ
  rw [relativeFinrank,← IsGalois.card_aut_eq_finrank]
  exact (Nat.card_congr e.toEquiv).symm

theorem field_degree_le (n a : ℕ) (η : GQ →* Multiplicative (ZMod (p.val ^ a)))
    (hη : IsLocallyConstant η) (hp : 3 ≤ p.val) (hi : (L).IsIrreducible)
    (h₂ : Fintype.card ι = 2) :
    relativeFinrank (exposure_le E p (level p n) z η (level_lc p n)) ≤
      Nat.card (Delta E p) * p.val ^ (a+4) := by
  rw [exposure_card E p _ _ _ (level_lc p n) hη]
  exact exposure_degree E p n hp hi z a _ h₂

open NumberField

include hχ hξ in
theorem field_number : NumberField (exposure E p χ z ξ) := by
  let _ := (galois E p (χ.prod ξ) z (hχ.prodMk hξ)).1
  exact NumberField.of_module_finite ℚ _

include hξ in
theorem field_unram (n : ℕ) (q : Nat.Primes) (hne : q ≠ p) (hq : Ramification.Good E q)
    (hf : ∀ g ∈ inertia q, ξ (loc q g) = 1)
    (hu : ∀ i, restrictAt E p q (classes E p z i) ∈ unramifiedAt E p q) :
    let _ := field_number E p (level p n) z ξ (level_lc p n) hξ
    Unram (exposure E p (level p n) z ξ) q := by
  let _ := field_number E p (level p n) z ξ (level_lc p n) hξ
  refine recording_unram E p q ((level p n).prod ξ) z ((level_lc p n).prodMk hξ)
    hne hq (fun g hg => Prod.ext (level_unram p q n hne hg) (hf g hg)) ?_
  intro g hg i
  obtain ⟨w,hw⟩ := (restrictAt_unramified E p q (z i)).mp (hu i)
  rw [hw g hg,residual_unram E p q hne hq hg,Module.End.one_apply,sub_self]

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.relative_aut
#print axioms ECPoints.Curve.Sampling.exposure_aut
#print axioms ECPoints.Curve.Sampling.exposure_card
#print axioms ECPoints.Curve.Sampling.field_degree_le
#print axioms ECPoints.Curve.Sampling.field_number
#print axioms ECPoints.Curve.Sampling.field_unram
