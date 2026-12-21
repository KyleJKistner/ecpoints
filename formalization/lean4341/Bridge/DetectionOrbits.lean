import Bridge.DetectionField

/-!
# Decomposition orbits at the rational support

Let X be a transitive set for the rational restricted Galois group.
For a chosen element x let K be the fixed field of its stabilizer.
The decomposition orbits on X over retained rational places are
in bijection with retained places of K, including at ramified primes.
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
variable {U : Subgroup (GKS (support (⊥ : IntermediateField ℚ ℂ) t))}
  (eq : GK K = U.comap (pi t))
  {X : Type} [MulAction (GKS (support (⊥ : IntermediateField ℚ ℂ) t)) X]
  [MulAction.IsPretransitive (GKS (support (⊥ : IntermediateField ℚ ℂ) t)) X]
  (x : X) (hU : MulAction.stabilizer (GKS (support (⊥ : IntermediateField ℚ ℂ) t)) x = U)

include eq hU in
theorem card_action : Nat.card X = Module.finrank ℚ K := by
  have e := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (R) x)
  rw [MulAction.orbit_eq_univ,Nat.card_congr (Equiv.Set.univ X),hU] at e
  rw [degree_index eq]
  exact e

include eq hU in
theorem card_action_even {p : ℕ} [Fact p.Prime] (fix : ∀ g, tateLine K p g = 1)
    (odd : 2 < p) : Nat.card X = 2 * (Module.finrank ℚ K / 2) := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [real_zero fix odd] at h
  rw [card_action eq x hU]
  omega

variable (X) in
abbrev localOrbits (w : T) : Type :=
  letI := MulAction.compHom X (Procyclic.quotientLoc T (pointAt w.val))
  MulAction.orbitRel.Quotient (localGal B (pointAt w.val)) X

def localClass (w : T) (y : X) : localOrbits X w :=
  letI := MulAction.compHom X (Procyclic.quotientLoc T (pointAt w.val))
  Quotient.mk (MulAction.orbitRel (localGal B (pointAt w.val)) X) y

omit [MulAction.IsPretransitive (GKS (support (⊥ : IntermediateField ℚ ℂ) t)) X] in
lemma localClass_iff (w : T) (y z : X) :
    localClass w z = localClass w y ↔
    ∃ g : localGal B (pointAt w.val), Procyclic.quotientLoc T (pointAt w.val) g • y = z := by
  let := MulAction.compHom X (Procyclic.quotientLoc T (pointAt w.val))
  exact Quotient.eq.trans MulAction.orbitRel_apply

variable (K) in
def liftPlace (w : T) (σ : GQ) : S :=
  ⟨finPlace K ((pointAt w.val).comp σ.toRingHom), (support_finPlace K _).mpr w.property⟩

variable (K) in
lemma liftPlace_comap (w : T) (σ : GQ) :
    (liftPlace K w σ).val.comap (inc (bot_le : B ≤ K)) = w.val := by
  change (finPlace K _).comap _ = _
  rw [comap_finPlace]
  exact ((finPlace_eq_iff ..).mpr (samePlace_pre (pointAt w.val) (bottom σ))).symm.trans
    (finPlace_pointAt _)

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)

variable (K) in
lemma same_iff {σ τ : GQ} :
    finPlace K (ι.comp σ.toRingHom) = finPlace K (ι.comp τ.toRingHom) ↔
      ∃ (g : GQp ℓ) (δ : GK K), resQ ι g * σ * δ.val = τ := by
  rw [finPlace_eq_iff,samePlace_iff_orbit]
  constructor
  · rintro ⟨g,δ,h⟩
    refine ⟨g,δ,AlgEquiv.ext fun a => ι.injective ?_⟩
    change ι (resQ ι g (σ (δ.val a))) = _
    rw [resQ_apply]
    exact DFunLike.congr_fun h a
  · rintro ⟨g,δ,rfl⟩
    refine ⟨g,δ,RingHom.ext fun a => ?_⟩
    exact (resQ_apply ι g (σ (δ.val a))).symm

omit [MulAction.IsPretransitive (GKS (support (⊥ : IntermediateField ℚ ℂ) t)) X] in
include eq hU in
lemma liftPlace_iff (w : T) (σ τ : GQ) :
    liftPlace K w σ = liftPlace K w τ ↔
      localClass w (pi t τ • x) = localClass w (pi t σ • x) := by
  have hm (δ : GQ) : δ ∈ GK K ↔ pi t δ • x = x := by
    rw [eq,Subgroup.mem_comap,← hU,MulAction.mem_stabilizer_iff]
  rw [Subtype.ext_iff,localClass_iff]
  change finPlace K ((pointAt w.val).comp σ.toRingHom) =
    finPlace K ((pointAt w.val).comp τ.toRingHom) ↔ _
  rw [same_iff]
  constructor
  · rintro ⟨g,δ,rfl⟩
    refine ⟨⟨g,by rw [localGal_bot]; trivial⟩,?_⟩
    change pi t (resQ (pointAt w.val) g) • (pi t σ • x) = _
    rw [map_mul,map_mul,mul_smul,(hm δ).mp δ.property,mul_smul]
  · rintro ⟨g,hg⟩
    let a := resQ (pointAt w.val) g.val * σ
    have ha : pi t a • x = pi t τ • x := by rw [map_mul,mul_smul]; exact hg
    have hd : a⁻¹ * τ ∈ GK K := by
      rw [hm,map_mul,map_inv,mul_smul,← ha,inv_smul_smul]
    exact ⟨g.val,⟨_,hd⟩,mul_inv_cancel_left a τ⟩

lemma orbit_lifts (w : T) (q : localOrbits X w) :
    ∃ σ : GQ, localClass w (pi t σ • x) = q := by
  obtain ⟨m,hm⟩ := MulAction.exists_smul_eq (R) x q.out
  obtain ⟨σ,rfl⟩ := pi_surjective t m
  exact ⟨σ,(congrArg (localClass w) hm).trans q.out_eq⟩

variable (K) in
def orbitPlace (w : T) (q : localOrbits X w) : S :=
  liftPlace K w (orbit_lifts x w q).choose

include eq hU in
lemma orbitPlace_apply (w : T) (σ : GQ) :
    orbitPlace K x w (localClass w (pi t σ • x)) = liftPlace K w σ :=
  (liftPlace_iff eq x hU _ _ _).mpr (orbit_lifts x w _).choose_spec.symm


variable (K) in
lemma orbitPlace_comap (w : T) (q : localOrbits X w) :
    (orbitPlace K x w q).val.comap (inc (bot_le : B ≤ K)) = w.val :=
  liftPlace_comap K w _

include eq hU in
lemma orbitPlace_injective : Injective (fun a : Σ w : T, localOrbits X w =>
    orbitPlace K x a.1 a.2) := by
  rintro ⟨w,q⟩ ⟨w',q'⟩ h
  change orbitPlace K x w q = orbitPlace K x w' q' at h
  have e : w = w' := by
    apply Subtype.ext
    rw [← orbitPlace_comap K x w q,h,orbitPlace_comap]
  subst w'
  have a := (liftPlace_iff eq x hU w (orbit_lifts x w q).choose
    (orbit_lifts x w q').choose).mp h
  rw [(orbit_lifts x w q).choose_spec,(orbit_lifts x w q').choose_spec] at a
  rw [a]

variable (K) in
lemma exists_liftPlace (v : S) : ∃ (w : T) (σ : GQ), liftPlace K w σ = v := by
  have h (q : ℕ) [Fact q.Prime] (κ : qbar →+* Qpbar q) (hq : q = v.val.resPrime.val) :
      ∃ σ : GQ, finPlace K (κ.comp σ.toRingHom) = v.val := by
    subst q
    obtain ⟨a,ha⟩ := exists_gq_comp κ (pointAt v.val)
    exact ⟨a,by rw [ha,finPlace_pointAt]⟩
  let w := finPlace B (pointAt v.val)
  have hw : w.resPrime = v.val.resPrime := Subtype.ext (resPrime_finPlace B (pointAt v.val))
  have hm : w ∈ T := by
    change w.resPrime ∈ t
    rw [hw]
    exact v.property
  obtain ⟨σ,hσ⟩ := h _ (pointAt w) (congrArg Subtype.val hw)
  exact ⟨⟨w,hm⟩,σ,Subtype.ext hσ⟩

include eq hU in
lemma orbitPlace_surjective : Surjective (fun a : Σ w : T, localOrbits X w =>
    orbitPlace K x a.1 a.2) := by
  intro v
  obtain ⟨w,σ,hσ⟩ := exists_liftPlace K v
  exact ⟨⟨w,localClass w (pi t σ • x)⟩,(orbitPlace_apply eq x hU w σ).trans hσ⟩

def placesEquiv : (Σ w : T, localOrbits X w) ≃ S :=
  Equiv.ofBijective _ ⟨orbitPlace_injective eq x hU,orbitPlace_surjective eq x hU⟩

include eq hU in
theorem orbit_count [Fintype T] [Finite X] :
    (∑ w : T, Nat.card (localOrbits X w)) = Nat.card S := by
  rw [← Nat.card_congr (placesEquiv eq x hU)]
  exact Nat.card_sigma.symm

end ECPoints.Global.Detection

#print axioms ECPoints.Global.Detection.card_action
#print axioms ECPoints.Global.Detection.orbit_count
