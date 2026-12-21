import Selmer.GoodPlaceTower

/-!
# Full finite-level control at the omitted places

Geometric Kummer tests on the omitted local groups recover the exact
finite subgroup defined by AllPlaces. Once the retained comparisons are
known, the preimage statement holds on the full global H¹.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.GoodPlace
open Filter Primitive Bar FibreSubgroup AllPlaces KummerPreimage
open Boundary ContinuousFibre

variable {Γ Λ G I J R S V D : Type*} [Group Γ] [Group Λ] [Group G]
    [CommRing R] [CommRing S] [AddCommGroup V] [Module S V]
    [AddCommGroup D] [Module R D] {f : R →+* S} {r : R}

namespace Model
variable {N : G → Filter G} {L : G →* Module.End S V} {H : G →* Module.End R D}
    {U : Subgroup G} (W : Model H N U) (X : GlobalTorsion.Sequence f r L H)

theorem finite_test (x : H1 L N) :
    x ∈ Wild.kummer (finiteEmbedding X W.E) N ↔ onSubgroup L N U x = 0 :=
  W.C.finite_kummer X W.gen W.divide x

theorem inverse_image (x : H1 L N) :
    x ∈ Wild.kummer (finiteEmbedding X W.E) N ↔ X.mapH N x ∈ W.kummer :=
  finite_iff X x

end Model

namespace Omitted
variable {N : Γ → Filter Γ} {M : Λ → Filter Λ} {q : Λ →* Γ}
    {A : Sites Γ I} {O : ∀ v, A.D v → Filter (A.D v)}
    {L : Γ →* Module.End S V} {H : Γ →* Module.End R D}
    (U : Omitted Λ J M) (T : Retained A O q M) (X : GlobalTorsion.Sequence f r L H)
    (W : ∀ j, Model ((H.comp q).comp (U.loc j)) (U.near j) (U.inertia j))

theorem finite_local (j : J) (x : H1 (L.comp q) M) :
    U.restrict (L.comp q) j x ∈ Wild.kummer
      (finiteEmbedding ((X.restrict q).restrict (U.loc j)) (W j).E) (U.near j) ↔
      onSubgroup (L.comp q) M (U.image j) x = 0 :=
  ((W j).finite_test _ _).trans (U.inertia_iff _ j x).symm

theorem finite_global (P : ∀ v, Submodule S (H1 (L.comp (A.loc v)) (O v)))
    (x : H1 (L.comp q) M) :
    x ∈ T.subgroup L U.image P ↔
      (∀ v, T.restrict L v x ∈ (P v).map (T.localInflate L v)) ∧
      (∀ j, U.restrict (L.comp q) j x ∈ Wild.kummer
        (finiteEmbedding ((X.restrict q).restrict (U.loc j)) (W j).E) (U.near j)) := by
  rw [T.mem_subgroup]
  exact and_congr Iff.rfl (forall_congr' fun j => (U.finite_local X W j x).symm)

theorem naturality (j : J) (x : H1 (L.comp q) M) :
    U.restrict (H.comp q) j ((X.restrict q).mapH M x) =
      ((X.restrict q).restrict (U.loc j)).mapH (U.near j) (U.restrict (L.comp q) j x) := by
  obtain ⟨z,rfl⟩ := (boundaries (L.comp q) M).mkQ_surjective x
  rfl

include W in
theorem inertia_control (j : J) (x : H1 (L.comp q) M) :
    onSubgroup (L.comp q) M (U.image j) x = 0 ↔
    onSubgroup (H.comp q) M (U.image j) ((X.restrict q).mapH M x) = 0 := by
  rw [← U.finite_local X W,(W j).inverse_image,← U.naturality,U.local_iff _ j (W j)]

variable (F : Diagram A L N O) (Q : Cover q N M U.image)

theorem inflate_map (x : H1 L N) :
    (X.restrict q).mapH M (Q.inflate L x) = Q.inflate H (X.mapH N x) := by
  obtain ⟨z,rfl⟩ := (boundaries L N).mkQ_surjective x
  rfl

def finiteConditions (v : I) := LinearMap.range (positiveMap (F.pos v))

include Q in
theorem preimage (P : ∀ v, Submodule R (H1 (H.comp (A.loc v)) (O v)))
    (retained : X.Preimage F P) (x : H1 (L.comp q) M) :
    x ∈ T.subgroup L U.image (finiteConditions F) ↔
      (X.restrict q).mapH M x ∈ U.geometric T H P W := by
  rw [U.geometric_eq]
  by_cases h : ∀ j, onSubgroup (L.comp q) M (U.image j) x = 0
  · obtain ⟨y,rfl⟩ := (Q.image_iff x).mpr h
    rw [U.inflate_map X Q,Q.mem_iff F T,Q.mem_iff F T]
    exact X.sel_iff F P retained y
  · rw [T.mem_subgroup,T.mem_subgroup]
    exact iff_of_false (fun p => h p.2)
      (fun p => h (fun j => (U.inertia_control X W j x).mpr (p.2 j)))

end Omitted
end Selmer.GoodPlace

#print axioms Selmer.GoodPlace.Model.finite_test
#print axioms Selmer.GoodPlace.Omitted.finite_global
#print axioms Selmer.GoodPlace.Omitted.inertia_control
#print axioms Selmer.GoodPlace.Omitted.preimage
