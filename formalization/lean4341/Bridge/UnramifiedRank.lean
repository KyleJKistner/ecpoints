import Bridge.UnramifiedCycles

/-!
# Unramified cohomology in the local row complex

For a profinite `G` with inertia `I` and degree quotient `ℤ̂`, evaluation on
Frobenius identifies unramified `PlaceH1` with `Vᴵ / (F-1)Vᴵ`. In particular
its dimension is `dim Vᴳ`. The definition agrees with the inertia kernel
in the archive's `FibreSubgroup.H1`, including for nontrivial inertia action.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
namespace ECPoints.Local.Unramified
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open Representation Function Module Filter
open Selmer ResidualRows Primitive Bar Boundary ContinuousFibre
open scoped Topology

variable {G k V : Type} [Group G] [TopologicalSpace G] [Field k] [AddCommGroup V] [Module k V]
  {I : Subgroup G} {F : G} {μ : Representation k G V}

/-- Classes admitting a representative vanishing on inertia. -/
def classes (μ : Representation k G V) (I : Subgroup G) : Submodule k (PlaceH1 μ (𝓝)) :=
  placeImage μ (𝓝) (vanishing k V I)

theorem mem_classes (x : PlaceH1 μ (𝓝)) :
    x ∈ classes μ I ↔ ∃ a : placeCycles μ (𝓝),
      (∀ i ∈ I, a.val i = 0) ∧ (placeBoundaries μ (𝓝)).mkQ a = x := Iff.rfl

/-- The local rows and good-place complexes present the same first cohomology. -/
def archiveEquiv (μ : Representation k G V) :
    PlaceH1 μ (𝓝) ≃ₗ[k] FibreSubgroup.H1 μ (𝓝) :=
  Submodule.quotEquivOfEq (placeBoundaries μ (𝓝)) (FibreSubgroup.boundaries μ (𝓝)) (by
    ext a
    exact ⟨fun ⟨v,h⟩ => ⟨v,h.symm⟩,fun ⟨v,h⟩ => ⟨v,h.symm⟩⟩)

theorem archiveEquiv_mk (a : placeCycles μ (𝓝)) :
    archiveEquiv μ ((placeBoundaries μ (𝓝)).mkQ a) =
      (FibreSubgroup.boundaries μ (𝓝)).mkQ a := rfl

/-- Principal cocycle of an arbitrary coefficient. -/
def principal (lc : IsLocallyConstant μ) (v : V) : placeCycles μ (𝓝) :=
  ⟨d0 μ v, (IsLocallyConstant.iff_eventually_eq _).mp (lc.comp (fun l => l v - v)),
    d1_d0 μ v⟩

theorem principal_zero (lc : IsLocallyConstant μ) (v : V) :
    (placeBoundaries μ (𝓝)).mkQ (principal lc v) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨v,rfl⟩

theorem archive_zero (I : Subgroup G) (a : placeCycles μ (𝓝)) :
    AllPlaces.onSubgroup μ (𝓝) I (archiveEquiv μ ((placeBoundaries μ (𝓝)).mkQ a)) = 0 ↔
      ∃ v : V, ∀ i ∈ I, μ i v - v = a.val i := by
  rw [archiveEquiv_mk]
  unfold AllPlaces.onSubgroup
  erw [AllPlaces.pullH_mk, FibreSubgroup.class_zero]
  exact ⟨fun ⟨v,h⟩ => ⟨v, fun i hi => congrFun h ⟨i,hi⟩⟩,
    fun ⟨v,h⟩ => ⟨v, funext fun i => h i.val i.property⟩⟩

/-- Correct for ramified modules. Subtracting a principal cocycle is essential. -/
theorem classes_eq_ker (I : Subgroup G) (lc : IsLocallyConstant μ) :
    classes μ I = LinearMap.ker
      (AllPlaces.onSubgroup μ (𝓝) I ∘ₗ (archiveEquiv μ).toLinearMap) := by
  ext x
  rw [mem_classes, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (archive_zero I a).mpr ⟨0,fun i hi => by rw [map_zero, sub_zero, ha i hi]⟩
  · obtain ⟨a,rfl⟩ := (placeBoundaries μ (𝓝)).mkQ_surjective x
    rw [archive_zero]
    rintro ⟨v,h⟩
    refine ⟨a - principal lc v,?_,by rw [map_sub,principal_zero,sub_zero]⟩
    intro i hi
    change a.val i - (μ i v - v) = 0
    rw [h i hi, sub_self]

omit [TopologicalSpace G] in
theorem ker_principal (μ : Representation k G V) :
    LinearMap.ker (FibreSubgroup.principal μ) = μ.invariants := by
  ext v
  rw [LinearMap.mem_ker, Representation.mem_invariants]
  exact ⟨fun h g => sub_eq_zero.mp (congrFun h g),
    fun h => funext (fun g => sub_eq_zero.mpr (h g))⟩

/-- Quotient map restricted to unramified representatives. -/
def project (μ : Representation k G V) (I : Subgroup G) : cycles μ I →ₗ[k] classes μ I where
  toFun a := ⟨(placeBoundaries μ (𝓝)).mkQ a.val,
    (mem_classes _).mpr ⟨a.val,vanishes a,rfl⟩⟩
  map_add' a b := Subtype.ext (map_add _ a.val b.val)
  map_smul' r a := Subtype.ext (map_smul _ r a.val)

theorem project_surjective (μ : Representation k G V) (I : Subgroup G) :
    Surjective (project μ I) := by
  intro x
  obtain ⟨a,h,e⟩ := (mem_classes _).mp x.property
  exact ⟨⟨a,h⟩, Subtype.ext e⟩

/-- The restriction of the principal cocycle to inertia-fixed coefficients. -/
def boundary (lc : IsLocallyConstant μ) (v : fixed μ I) : cycles μ I :=
  ⟨principal lc v.val, fun i hi => sub_eq_zero.mpr ((mem_fixed _).mp v.property i hi)⟩

theorem project_zero_iff (lc : IsLocallyConstant μ) (a : cycles μ I) :
    project μ I a = 0 ↔ ∃ v : fixed μ I, boundary lc v = a := by
  constructor
  · intro e
    have e' : (placeBoundaries μ (𝓝)).mkQ a.val = 0 := congrArg Subtype.val e
    obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp e'
    have hv' : v ∈ fixed μ I := (mem_fixed _).mpr fun i hi =>
      sub_eq_zero.mp ((congrFun hv i).symm.trans (vanishes a i hi))
    exact ⟨⟨v,hv'⟩,Subtype.ext (Subtype.ext hv.symm)⟩
  · rintro ⟨v,rfl⟩
    exact Subtype.ext (principal_zero lc v.val)


/-- Frobenius minus the identity on `Vᴵ`. -/
def difference (D : Degree I F) (μ : Representation k G V) : Module.End k (fixed μ I) :=
  action D μ F - 1

theorem difference_apply (D : Degree I F) (v : fixed μ I) :
    (difference D μ v).val = μ F v.val - v.val := rfl

theorem evaluate_boundary (D : Degree I F) (lc : IsLocallyConstant μ) (v : fixed μ I) :
    evaluate D μ (boundary lc v) = difference D μ v := rfl

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem mem_ker_difference (D : Degree I F) (lc : IsLocallyConstant μ) (v : fixed μ I) :
    v ∈ LinearMap.ker (difference D μ) ↔ v.val ∈ μ.invariants := by
  rw [LinearMap.mem_ker, ← evaluate_boundary D lc, Representation.mem_invariants]
  constructor
  · intro h g
    have e : boundary lc v = 0 :=
      evaluate_injective D μ (h.trans (map_zero _).symm)
    exact sub_eq_zero.mp (congrFun (congrArg (fun a : cycles μ I => a.val.val) e) g)
  · intro h
    apply Subtype.ext
    exact sub_eq_zero.mpr (h F)

theorem map_ker_difference (D : Degree I F) (lc : IsLocallyConstant μ) :
    (LinearMap.ker (difference D μ)).map (fixed μ I).subtype = μ.invariants := by
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (mem_ker_difference D lc w).mp hw
  · intro h
    have hv : v ∈ fixed μ I :=
      (mem_fixed _).mpr (fun i _ => (Representation.mem_invariants μ v).mp h i)
    exact ⟨⟨v,hv⟩,(mem_ker_difference D lc _).mpr h,rfl⟩

theorem finrank_ker_difference (D : Degree I F) (lc : IsLocallyConstant μ) :
    finrank k (LinearMap.ker (difference D μ)) = finrank k μ.invariants := by
  rw [← map_ker_difference D lc]
  exact (Submodule.equivMapOfInjective _ (fixed μ I).subtype_injective _).finrank_eq

variable [Finite V]

/-- Assign to a desired Frobenius value the class of the unique cocycle with that value. -/
def fromValue (D : Degree I F) (lc : IsLocallyConstant μ) :
    fixed μ I →ₗ[k] classes μ I :=
  project μ I ∘ₗ (evalEquiv D lc).symm.toLinearMap

theorem fromValue_eval (D : Degree I F) (lc : IsLocallyConstant μ) (a : cycles μ I) :
    fromValue D lc (evaluate D μ a) = project μ I a := by
  change project μ I ((evalEquiv D lc).symm (evalEquiv D lc a)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem fromValue_surjective (D : Degree I F) (lc : IsLocallyConstant μ) :
    Surjective (fromValue D lc) := (project_surjective μ I).comp (evalEquiv D lc).symm.surjective

theorem ker_fromValue (D : Degree I F) (lc : IsLocallyConstant μ) :
    LinearMap.ker (fromValue D lc) = LinearMap.range (difference D μ) := by
  ext x
  obtain ⟨a,rfl⟩ := evaluate_surjective D lc x
  rw [LinearMap.mem_ker,fromValue_eval,project_zero_iff lc,LinearMap.mem_range]
  exact ⟨fun ⟨v,h⟩ => ⟨v,congrArg (evaluate D μ) h⟩,
    fun ⟨v,h⟩ => ⟨v,evaluate_injective D μ h⟩⟩

/-- The unramified quotient formula in the archive's `PlaceH1`. -/
def quotientEquiv (D : Degree I F) (lc : IsLocallyConstant μ) :
    ((fixed μ I) ⧸ LinearMap.range (difference D μ)) ≃ₗ[k] classes μ I :=
  (Submodule.quotEquivOfEq _ _ (ker_fromValue D lc).symm).trans
    ((fromValue D lc).quotKerEquivOfSurjective (fromValue_surjective D lc))

theorem quotientEquiv_eval (D : Degree I F) (lc : IsLocallyConstant μ) (a : cycles μ I) :
    quotientEquiv D lc (Submodule.Quotient.mk (evaluate D μ a)) = project μ I a :=
  fromValue_eval D lc a

/-- Rank-nullity converts the Frobenius quotient into global fixed-space dimension. -/
theorem finrank_classes (D : Degree I F) (lc : IsLocallyConstant μ) :
    finrank k (classes μ I) = finrank k μ.invariants := by
  rw [← (quotientEquiv D lc).finrank_eq, ← finrank_ker_difference D lc]
  have h := (difference D μ).finrank_range_add_finrank_ker
  have e := (LinearMap.range (difference D μ)).finrank_quotient_add_finrank
  omega

theorem finite_classes (D : Degree I F) (lc : IsLocallyConstant μ) :
    Finite (classes μ I) := Finite.of_surjective _ (fromValue_surjective D lc)

/-- The same rank statement with the kernel used by `GeoRank.dimension_local`. -/
theorem finrank_classes_principal (D : Degree I F) (lc : IsLocallyConstant μ) :
    finrank k (classes μ I) = finrank k (LinearMap.ker (FibreSubgroup.principal μ)) := by
  rw [ker_principal, finrank_classes D lc]

#print axioms classes_eq_ker
#print axioms ker_fromValue
#print axioms quotientEquiv
#print axioms quotientEquiv_eval
#print axioms finrank_classes
#print axioms finite_classes
#print axioms finrank_classes_principal
end ECPoints.Local.Unramified
