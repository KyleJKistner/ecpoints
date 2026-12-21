import Bridge.DetectionExact

/-!
# The arithmetic subgroup in the permutation argument

For a subgroup of the rational restricted Galois group, identify it
with the restricted Galois group of its fixed field. No normality
of the subgroup, or of the number field, is assumed. Every embedding
above a retained place is compared with a rational one up to conjugacy.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
namespace ECPoints.Global.Detection
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Filter Topology Function
open scoped Classical
variable {K : IntermediateField ℚ ℂ} [NumberField K] {t : Set Nat.Primes}
local notation "B" => (⊥ : IntermediateField ℚ ℂ)
local notation "T" => support B t
local notation "R" => GKS T
local notation "S" => support K t
local notation "π" => QuotientGroup.mk' (ramKernel S)

def bottom : GQ →* GK B :=
  (MonoidHom.id _).codRestrict (GK B) (fun g => by rw [GK_bot]; trivial)

variable (t) in
def pi : GQ →* R := (QuotientGroup.mk' (ramKernel T)).comp bottom

variable (t) in
lemma pi_surjective : Surjective (pi t) := by
  intro g
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (ramKernel T) g
  exact ⟨x.val,rfl⟩

variable (t) in
lemma pi_continuous : Continuous (pi t) :=
  QuotientGroup.continuous_mk.comp (show Continuous bottom from
    continuous_id.subtype_mk _)

variable (U : Subgroup (GKS (support (⊥ : IntermediateField ℚ ℂ) t)))

lemma exists_field (hU : IsOpen (U : Set R)) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ GK K = U.comap (pi t) :=
  exists_GK_eq _ (hU.preimage (pi_continuous t))

variable {U} (eq : GK K = U.comap (pi t))

include eq in
lemma degree_index : Module.finrank ℚ K = U.index := by
  rw [← index_GK,eq,Subgroup.index_comap_of_surjective _ (pi_surjective t)]

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)

variable (K) in
lemma support_finPlace : finPlace K ι ∈ S ↔ (⟨ℓ,Fact.out⟩ : Nat.Primes) ∈ t := by
  have h : (finPlace K ι).resPrime = (⟨ℓ,Fact.out⟩ : Nat.Primes) :=
    Subtype.ext (resPrime_finPlace K ι)
  change (finPlace K ι).resPrime ∈ t ↔ _
  rw [h]
  exact Iff.rfl

lemma pi_inertia (hv : finPlace B ι ∉ T) {g : GQp ℓ} (hg : g ∈ inertia ℓ) :
    pi t (resQ ι g) = 1 := by
  apply (QuotientGroup.eq_one_iff (N := ramKernel T) (bottom (resQ ι g))).mpr
  exact inertiaAt_le_ramKernel T hv
    (show bottom (resQ ι g) ∈ inertiaAt B ι from
      ⟨⟨g,by rw [localGal_bot]; trivial⟩,hg,rfl⟩)

variable (K t) in
def restriction : GK K →* R := (pi t).comp (GK K).subtype

variable (K t) in
omit [NumberField K] in
lemma restriction_continuous : Continuous (restriction K t) :=
  (pi_continuous t).comp continuous_subtype_val

variable (K t) in
lemma ramKernel_le_ker : ramKernel S ≤ (restriction K t).ker := by
  apply ramKernel_le_normal S (IsClosed.preimage (restriction_continuous K t) isClosed_singleton)
  rintro v hv _ ⟨g,hg,rfl⟩
  apply pi_inertia (pointAt v) _ hg
  rw [support_finPlace,show (⟨v.resPrime.val,Fact.out⟩ : Nat.Primes) = v.resPrime from rfl]
  exact hv

include eq in
lemma ker_le_ramKernel : (restriction K t).ker ≤ ramKernel S := by
  let V := (ramKernel S).map (GK K).subtype
  have hc : IsClosed (V : Set GQ) :=
    ((show IsClosed (ramKernel S : Set (GK K)) from inferInstance).isCompact.image
      continuous_subtype_val).isClosed
  have h : ramKernel T ≤ V.comap (GK B).subtype := by
    apply ramKernel_le T (hc.preimage continuous_subtype_val)
    intro q hq κ hv
    rintro _ ⟨g,hg,rfl⟩
    have hin : resQ κ g ∈ GK K := by
      rw [eq,Subgroup.mem_comap,pi_inertia κ hv (show g.val ∈ inertia q from hg)]
      exact U.one_mem
    let r : localGal K κ := ⟨g.val,(mem_localGal K κ).mpr hin⟩
    have hvK : finPlace K κ ∉ S := by
      rwa [support_finPlace] at hv ⊢
    refine ⟨resK K κ r,inertiaAt_le_ramKernel S hvK ?_,rfl⟩
    exact ⟨r,hg,rfl⟩
  intro g hg
  have hm := h ((QuotientGroup.eq_one_iff (N := ramKernel T) (bottom g.val)).mp hg)
  obtain ⟨a,ha,e⟩ := hm
  exact (show a = g from Subtype.ext e) ▸ ha

def fieldHom : GKS S →* U :=
  QuotientGroup.lift (ramKernel S)
    ((restriction K t).codRestrict U (fun g => (show g.val ∈ U.comap (pi t) from
      by rw [← eq]; exact g.property)))
    (fun _ h => Subtype.ext (ramKernel_le_ker K t h))

lemma fieldHom_apply (g : GK K) : (fieldHom eq (π g)).val = pi t g.val := rfl

lemma fieldHom_bijective : Bijective (fieldHom eq) := by
  constructor
  · apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro a ha
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (ramKernel S) a
    exact (QuotientGroup.eq_one_iff (N := ramKernel S) g).mpr
      (ker_le_ramKernel eq (show g ∈ (restriction K t).ker from
        congrArg Subtype.val ((fieldHom eq).mem_ker.mp ha)))
  · intro a
    obtain ⟨g,hg⟩ := pi_surjective t a.val
    have hm : g ∈ GK K := by
      rw [eq,Subgroup.mem_comap,hg]
      exact a.property
    exact ⟨π ⟨g,hm⟩,Subtype.ext hg⟩

lemma fieldHom_continuous : Continuous (fieldHom eq) := by
  apply (QuotientGroup.isQuotientMap_mk (ramKernel S)).continuous_iff.mpr
  exact (restriction_continuous K t).subtype_mk _

def fieldEquiv : GKS S ≃ₜ* U :=
  let e := MulEquiv.ofBijective (fieldHom eq) (fieldHom_bijective eq)
  have hc : Continuous e := fieldHom_continuous eq
  ⟨e,hc,(e.toEquiv.toHomeomorphOfContinuousClosed hc hc.isClosedMap).continuous_symm⟩

lemma fieldEquiv_apply (g : GK K) : (fieldEquiv eq (π g)).val = pi t g.val := rfl

/-- Two p-adic embeddings of the algebraic numbers differ by a global
Galois automorphism. No lift of the restricted quotient is chosen here. -/
lemma field_site {q : ℕ} [Fact q.Prime] (κ : qbar →+* Qpbar q) (h : q = ℓ) :
    ∃ (σ : R) (l : localGal K ι →* localGal B κ),
      Continuous l ∧ ∀ g, (fieldEquiv eq (Procyclic.quotientLoc S ι g)).val =
        σ⁻¹ * Procyclic.quotientLoc T κ (l g) * σ := by
  subst q
  obtain ⟨a,ha⟩ := exists_gq_comp κ ι
  let l : localGal K ι →* localGal B κ :=
    (localGal K ι).subtype.codRestrict (localGal B κ) (fun _ => by rw [localGal_bot]; trivial)
  refine ⟨pi t a,l,continuous_subtype_val.subtype_mk _,fun g => ?_⟩
  change pi t (resQ ι g.val) = (pi t a)⁻¹ * pi t (resQ κ g.val) * pi t a
  rw [← map_inv,← map_mul,← map_mul,← resQ_pre,ha]

lemma field_place (v : S) :
    ∃ (w : T) (σ : R) (l : localGal K (pointAt v.val) →* localGal B (pointAt w.val)),
      Continuous l ∧ ∀ g,
        (fieldEquiv eq (Procyclic.quotientLoc S (pointAt v.val) g)).val =
          σ⁻¹ * Procyclic.quotientLoc T (pointAt w.val) (l g) * σ := by
  let w := finPlace B (pointAt v.val)
  have hw : w.resPrime = v.val.resPrime := Subtype.ext (resPrime_finPlace B (pointAt v.val))
  have hm : w ∈ T := by
    change w.resPrime ∈ t
    rw [hw]
    exact v.property
  exact ⟨⟨w,hm⟩,field_site eq (pointAt v.val) (pointAt w) (congrArg Subtype.val hw)⟩

end ECPoints.Global.Detection
#print axioms ECPoints.Global.Detection.fieldEquiv
#print axioms ECPoints.Global.Detection.field_place
