import Bridge.CyclicOpen

/-!
# Open subgroups of the restricted Galois group

An open subgroup U of GKS S corresponds to a finite extension L/K,
with the upstairs support pulled back from S. This is the relative
version of Detection.fieldEquiv. Cyclic.ram_map_eq identifies the
ramification kernels even for non-normal L/K. The degree for Euler
counts is the absolute degree of K times the subgroup index.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5300
namespace ECPoints.Global.Procyclic.Defect
open OAI.NumberTheory.Transcendence Arith
open Cyclic Function Module Filter

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {S : Set (FinPlace K)} {U : Subgroup (GKS S)}

local notation "π" => QuotientGroup.mk' (ramKernel S)

theorem exists_relative (U : Subgroup (GKS S)) (op : IsOpen (U : Set (GKS S))) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ GKrel K L = U.comap π :=
  exists_GKrel_eq _ (op.preimage QuotientGroup.continuous_mk)

theorem upstairs_finite (hKL : K ≤ L) (hs : S.Finite) : (upstairs S hKL).Finite := by
  have h : ∀ᶠ v in cofinite, v ∉ S := by simpa [eventually_cofinite]
  simpa only [eventually_cofinite,not_not,upstairs] using
    (FinPlace.tendsto_comap (inc hKL)).eventually h

variable (hKL : K ≤ L) (eq : GKrel K L = U.comap (QuotientGroup.mk' (ramKernel S)))
local notation "T" => upstairs S hKL
local notation "r" => Subgroup.inclusion (GK_antitone hKL)

include eq hKL in
theorem relative_degree : finrank ℚ L = finrank ℚ K * U.index := by
  let := incAlg hKL
  rw [← Module.finrank_mul_finrank ℚ K L,← index_GKrel hKL,eq,
    Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]

include eq in
omit [NumberField L] in
theorem open_unramified : ramKernel S ≤ GKrel K L := by
  rw [eq]
  intro g hg
  change π g ∈ U
  rw [show π g = 1 from (QuotientGroup.eq_one_iff _).mpr hg]
  exact U.one_mem

include eq in
omit [NumberField L] in
theorem open_mem (g : GK L) : π ((r) g) ∈ U :=
  show (r) g ∈ U.comap π from eq ▸ (show (r) g ∈ GKrel K L from g.property)

def openRestriction : GK L →* U := ((π).comp (r)).codRestrict U (open_mem hKL eq)

theorem openRestriction_kernel : (openRestriction hKL eq).ker = ramKernel (T) := by
  apply SetLike.ext
  intro g
  have m := ram_map_eq S hKL (open_unramified eq)
  constructor
  · intro hg
    have h : (r) g ∈ ramKernel S := (QuotientGroup.eq_one_iff _).mp
      (congrArg (fun v : U => v.val) (MonoidHom.mem_ker.mp hg))
    rw [← m] at h
    obtain ⟨j,hj,e⟩ := h
    exact (Subgroup.inclusion_injective _ e) ▸ hj
  · intro hg
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [← m]
    exact ⟨g,hg,rfl⟩

def openHom : GKS (T) →* U :=
  QuotientGroup.lift (ramKernel (T)) (openRestriction hKL eq) (openRestriction_kernel hKL eq).ge

theorem openHom_bijective : Bijective (openHom hKL eq) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (ramKernel (T)) x
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [← openRestriction_kernel hKL eq]
    exact hx
  · intro x
    obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (ramKernel S) x.val
    have hm : g ∈ GKrel K L := by
      rw [eq,Subgroup.mem_comap,hg]
      exact x.property
    let j : GK L := ⟨g.val,hm⟩
    exact ⟨QuotientGroup.mk' (ramKernel (T)) j,Subtype.ext hg⟩

theorem openHom_continuous : Continuous (openHom hKL eq) := by
  apply (QuotientGroup.isQuotientMap_mk (ramKernel (T))).continuous_iff.mpr
  have hr : Continuous (r) := continuous_subtype_val.subtype_mk _
  exact (QuotientGroup.continuous_mk.comp hr).subtype_mk _

def openEquiv : GKS (T) ≃ₜ* U :=
  let e := MulEquiv.ofBijective (openHom hKL eq) (openHom_bijective hKL eq)
  have hc : Continuous e := openHom_continuous hKL eq
  ⟨e,hc,(e.toEquiv.toHomeomorphOfContinuousClosed hc hc.isClosedMap).continuous_symm⟩

theorem openEquiv_apply (g : GK L) :
    (openEquiv hKL eq (QuotientGroup.mk' (ramKernel (T)) g)).val = π ((r) g) := rfl

end ECPoints.Global.Procyclic.Defect
#print axioms ECPoints.Global.Procyclic.Defect.relative_degree
#print axioms ECPoints.Global.Procyclic.Defect.openEquiv
