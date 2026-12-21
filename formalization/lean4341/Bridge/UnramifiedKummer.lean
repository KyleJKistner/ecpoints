import Bridge.UnramifiedPositive

/-!
# Relating the two positive local images

The integral control lemmas in the archive give an image of `positiveMap`
inside `FibreSubgroup.H1`. The local Euler argument uses `placeImage`
inside `PlaceH1` instead. We transport these images explicitly. At a place
equipped with the archive's good-reduction data this also gives the
unramified comparison for the finite geometric Kummer subgroup.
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

open KummerPreimage


variable {G k V : Type} [Group G] [TopologicalSpace G] [Field k] [AddCommGroup V] [Module k V]
  {I : Subgroup G} {F : G} {μ : Representation k G V}

/-- The chosen unramified condition has full `H⁰` and injective `H¹`. -/
theorem atPlace (I : Subgroup G) (lc : IsLocallyConstant μ) :
    FibreSubgroup.AtPlace (positive I lc) := by
  apply FibreSubgroup.AtPlace.of_primitive
  intro v h
  exact (mem_fixed v).mpr fun i hi => sub_eq_zero.mp (h.2 i hi)

/-- The two positive-image definitions coincide for every positive condition. -/
theorem archive_positive (P : Positive μ (𝓝)) (x : PlaceH1 μ (𝓝)) :
    x ∈ placeImage μ (𝓝) P.u1 ↔
      archiveEquiv μ x ∈ LinearMap.range (FibreSubgroup.positiveMap P) := by
  constructor
  · rintro ⟨a,h,rfl⟩
    exact ⟨(FibreSubgroup.positiveBoundaries P).mkQ ⟨a.val,a.property,h⟩,rfl⟩
  · rintro ⟨b,h⟩
    obtain ⟨a,rfl⟩ := (FibreSubgroup.positiveBoundaries P).mkQ_surjective b
    exact ⟨FibreSubgroup.forgetPositive P a,a.property.2,(archiveEquiv μ).injective h⟩

theorem archive_unramified (I : Subgroup G) (lc : IsLocallyConstant μ)
    (x : PlaceH1 μ (𝓝)) :
    x ∈ classes μ I ↔ AllPlaces.onSubgroup μ (𝓝) I (archiveEquiv μ x) = 0 := by
  rw [classes_eq_ker I lc, LinearMap.mem_ker]
  rfl

/-- The unramified positive map has image equal to the inertia kernel. -/
theorem range_positive (I : Subgroup G) (lc : IsLocallyConstant μ) :
    LinearMap.range (FibreSubgroup.positiveMap (positive I lc)) =
      LinearMap.ker (AllPlaces.onSubgroup μ (𝓝) I) := by
  ext x
  obtain ⟨y,rfl⟩ := (archiveEquiv μ).surjective x
  rw [← archive_positive, positive_image, archive_unramified I lc, LinearMap.mem_ker]

section Kummer
variable {R A B D : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup D] [Module R D] {J : G →* Module.End R D} {M : G →* AddMonoid.End A}
  {E : KummerPreimage.Embedding J M} {π : R} {f : R →+* k} {r : R}
  (X : GlobalTorsion.Sequence f r μ J) {W : Wild.Division π (𝓝) E}
  (C : GoodPlace.Reduction W I B) (gen : GoodPlace.Generates (𝓝) I C.frLift)
  (divide : ∀ x : D, ∃ y, π • y = x) (lc : IsLocallyConstant μ)

include C gen divide lc

/-- Comparison with the archive's finite geometric Kummer image. -/
theorem finite_kummer (x : PlaceH1 μ (𝓝)) :
    x ∈ classes μ I ↔
      archiveEquiv μ x ∈ Wild.kummer (GoodPlace.finiteEmbedding X E) (𝓝) := by
  rw [archive_unramified I lc, C.finite_kummer X gen divide]

/-- On representatives the same condition is principality in the ambient points. -/
theorem finite_principal (a : placeCycles μ (𝓝)) :
    (placeBoundaries μ (𝓝)).mkQ a ∈ classes μ I ↔
      Principal M (E.i ∘ X.i ∘ a.val) := by
  rw [finite_kummer X C gen divide lc,archiveEquiv_mk]
  exact Wild.mem_kummer (E := GoodPlace.finiteEmbedding X E) (N := (𝓝)) a

/-- A witness of finite-level comparison with the zero infinite-level
Kummer group suffices for equality with the unramified condition. -/
theorem comparison_image (P : Positive μ (𝓝))
    (control : ∀ x, x ∈ LinearMap.range (FibreSubgroup.positiveMap P) ↔
      X.mapH (𝓝) x = 0) :
    placeImage μ (𝓝) P.u1 = classes μ I := by
  ext x
  rw [archive_positive,control,C.finite_zero X gen divide,archive_unramified I lc]

variable {m : ℕ}

/-- Direct use of a certificate from `KummerPreimagePlaces`. -/
theorem certified_image (Y : GlobalTorsion.Sequence f (π ^ m) μ J)
    (P : Positive μ (𝓝)) (cert : Certified Y P ⊥) :
    placeImage μ (𝓝) P.u1 = classes μ I := by
  apply comparison_image Y C gen divide lc
  intro x
  rw [(comparisons Y P ⊥ cert).2,Submodule.mem_bot]

end Kummer
#print axioms atPlace
#print axioms archive_positive
#print axioms range_positive
#print axioms finite_kummer
#print axioms finite_principal
#print axioms comparison_image
#print axioms certified_image
end ECPoints.Local.Unramified
