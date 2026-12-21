import Selmer.GoodPlaceLocal
import Selmer.AllPlacesDual

/-!
# Full Selmer groups with geometric conditions at omitted places

Omitted decomposition groups need not embed in the global group. The
inertia test on their actual images agrees with restriction to local
inertia, by comparison of principal cochains. We then use the good
reduction calculation to replace these tests by geometric Kummer tests.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.GoodPlace
open Filter Primitive Bar FibreSubgroup AllPlaces KummerPreimage

variable {G R D : Type*} [Group G] [CommRing R] [AddCommGroup D] [Module R D]

structure Model (J : G →* Module.End R D) (N : G → Filter G) (I : Subgroup G) where
  A : Type*
  [geom : AddCommGroup A]
  M : G →* AddMonoid.End A
  E : Embedding J M
  π : R
  F : Wild.Division π N E
  B : Type*
  [special : AddCommGroup B]
  C : Reduction F I B
  gen : Generates N I C.frLift
  divide : ∀ x : D, ∃ y, π • y = x

attribute [instance] Model.geom Model.special

namespace Model
variable {J : G →* Module.End R D} {N : G → Filter G} {I : Subgroup G} (W : Model J N I)

/-- The geometric condition is a submodule even when scalar action is
given on torsion only. -/
def kummer : Submodule R (H1 J N) where
  carrier := {x | x ∈ Wild.kummer W.E N}
  zero_mem' := (Wild.kummer W.E N).zero_mem
  add_mem' := fun a b => (Wild.kummer W.E N).add_mem a b
  smul_mem' := by
    intro r x hx
    apply (W.C.kummer_iff W.gen W.divide _).mpr
    rw [map_smul,(W.C.kummer_iff W.gen W.divide _).mp hx,smul_zero]

theorem mem (x : H1 J N) : x ∈ W.kummer ↔ onSubgroup J N I x = 0 :=
  W.C.kummer_iff W.gen W.divide x

theorem geometric (z : cycles J N) :
    (boundaries J N).mkQ z ∈ W.kummer ↔ Principal W.M (W.E.i ∘ z.val) :=
  Wild.mem_kummer z

end Model

variable {Γ Λ I J : Type*} [Group Γ] [Group Λ] {M : Λ → Filter Λ}

/-- The original local groups at the omitted places. -/
structure Omitted (Λ J : Type*) [Group Λ] (M : Λ → Filter Λ) where
  G : J → Type*
  [grp : ∀ j, Group (G j)]
  near : ∀ j, G j → Filter (G j)
  loc : ∀ j, G j →* Λ
  cont : ∀ j g, Tendsto (loc j) (near j g) (M (loc j g))
  inertia : ∀ j, Subgroup (G j)

attribute [instance] Omitted.grp

namespace Omitted
variable (U : Omitted Λ J M) (K : Λ →* Module.End R D)

def image (j : J) := (U.inertia j).map (U.loc j)

def restrict (j : J) : H1 K M →ₗ[R] H1 (K.comp (U.loc j)) (U.near j) :=
  pullH K (K.comp (U.loc j)) (U.loc j) (U.cont j) (fun _ => rfl)

theorem inertia_iff (j : J) (x : H1 K M) :
    onSubgroup K M (U.image j) x = 0 ↔
      onSubgroup (K.comp (U.loc j)) (U.near j) (U.inertia j) (U.restrict K j x) = 0 := by
  obtain ⟨z,rfl⟩ := (boundaries K M).mkQ_surjective x
  unfold onSubgroup restrict
  rw [pullH_mk,pullH_mk,pullH_mk,class_zero,class_zero]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w,funext fun u => ?_⟩
    exact congrFun hw ⟨U.loc j u.val,Subgroup.mem_map.mpr ⟨u.val,u.property,rfl⟩⟩
  · rintro ⟨w,hw⟩
    refine ⟨w,funext fun a => ?_⟩
    obtain ⟨u,hu,he⟩ := Subgroup.mem_map.mp a.property
    change K a.val w - w = z.val a.val
    rw [← he]
    exact congrFun hw ⟨u,hu⟩

theorem local_iff (j : J) (W : Model (K.comp (U.loc j)) (U.near j) (U.inertia j))
    (x : H1 K M) :
    U.restrict K j x ∈ W.kummer ↔ onSubgroup K M (U.image j) x = 0 :=
  (W.mem _).trans (U.inertia_iff K j x).symm

variable {A : Boundary.Sites Γ I} {O : ∀ v, A.D v → Filter (A.D v)}
    {q : Λ →* Γ} {N : Γ → Filter Γ}
    (T : Retained A O q M) (H : Γ →* Module.End R D)
    (P : ∀ v, Submodule R (H1 (H.comp (A.loc v)) (O v)))
    (W : ∀ j, Model ((H.comp q).comp (U.loc j)) (U.near j) (U.inertia j))

/-- Full local conditions. Only the retained places use the finite-site
presentation. Every omitted place uses actual geometric points. -/
def geometric : Submodule R (H1 (H.comp q) M) :=
  (⨅ v, ((P v).map (T.localInflate H v)).comap (T.restrict H v)) ⊓
    (⨅ j, (W j).kummer.comap (U.restrict (H.comp q) j))

theorem geometric_eq :
    U.geometric T H P W = T.subgroup H U.image P := by
  ext x
  rw [T.mem_subgroup,geometric,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_iInf]
  exact and_congr Iff.rfl (forall_congr' fun j => U.local_iff _ j (W j) x)

theorem mem_geometric (z : cycles (H.comp q) M) :
    (boundaries (H.comp q) M).mkQ z ∈ U.geometric T H P W ↔
      (∀ v, T.restrict H v ((boundaries (H.comp q) M).mkQ z) ∈
        (P v).map (T.localInflate H v)) ∧
      ∀ j, Principal (W j).M ((W j).E.i ∘ z.val ∘ U.loc j) := by
  rw [geometric,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_iInf]
  refine and_congr Iff.rfl (forall_congr' fun j => ?_)
  rw [Submodule.mem_comap,restrict,pullH_mk,(W j).geometric]
  rfl

variable {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V]
  {L : Γ →* Module.End S V} (F : ContinuousFibre.Diagram A L N O)
  (Q : Cover q N M U.image)

/-- Inflation onto the Selmer group defined with omitted Kummer images. -/
def equiv : GlobalTorsion.Infinite F H P ≃ₗ[R] U.geometric T H P W :=
  (Q.equiv F T H P).trans (LinearEquiv.ofEq _ _ (U.geometric_eq T H P W).symm)

theorem equiv_val (x : GlobalTorsion.Infinite F H P) :
    (U.equiv T H P W F Q x).val = Q.inflate H x.val := rfl

def dual [StarRing R] (Y : Type*) [AddCommGroup Y] (r : R) :
    Duality.ModScalar (Duality.StarDual (GlobalTorsion.Infinite F H P) Y) r ≃ₗ[R]
      Duality.ModScalar (Duality.StarDual (U.geometric T H P W) Y) r :=
  AllPlaces.charactersMod (U.equiv T H P W F Q) Y r

end Omitted
end Selmer.GoodPlace

#print axioms Selmer.GoodPlace.Model.geometric
#print axioms Selmer.GoodPlace.Omitted.inertia_iff
#print axioms Selmer.GoodPlace.Omitted.geometric_eq
#print axioms Selmer.GoodPlace.Omitted.mem_geometric
#print axioms Selmer.GoodPlace.Omitted.equiv
#print axioms Selmer.GoodPlace.Omitted.equiv_val
#print axioms Selmer.GoodPlace.Omitted.dual
