import Selmer.AllPlacesInflation
import Selmer.GlobalTorsion

/-!
# Realization of a Selmer group on the full global group

The retained local groups map to the local groups of the quotient by
continuous surjections. At each retained place use the pullback of the
given local condition. At all omitted places impose vanishing on inertia.
Both tests are on ordinary continuous H¹ of the full group.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.AllPlaces
open Filter Boundary ContinuousFibre FibreSubgroup

variable {Γ Λ R D I J : Type*} [Group Γ] [Group Λ] [CommRing R] [AddCommGroup D] [Module R D]
  {N : Γ → Filter Γ} {M : Λ → Filter Λ} {A : Sites Γ I}
  {O : ∀ v, A.D v → Filter (A.D v)} {q : Λ →* Γ}

/-- The two restriction maps at each retained place form a commuting
square with the global quotient q and the local quotient proj. -/
structure Retained (A : Sites Γ I) (O : ∀ v, A.D v → Filter (A.D v))
    (q : Λ →* Γ) (M : Λ → Filter Λ) where
  B : I → Type*
  grp : ∀ v, Group (B v)
  near : ∀ v, B v → Filter (B v)
  loc : ∀ v, B v →* Λ
  proj : ∀ v, B v →* A.D v
  cont : ∀ v b, Tendsto (loc v) (near v b) (M (loc v b))
  cont_proj : ∀ v b, Tendsto (proj v) (near v b) (O v (proj v b))
  onto : ∀ v, Function.Surjective (proj v)
  square : ∀ v b, q (loc v b) = A.loc v (proj v b)

attribute [instance] Retained.grp

namespace Retained

/-- The frequent case in which the two diagrams use exactly the same
local groups. -/
def same (loc : ∀ v, A.D v →* Λ)
    (cont : ∀ v b, Tendsto (loc v) (O v b) (M (loc v b)))
    (square : ∀ v b, q (loc v b) = A.loc v b) : Retained A O q M where
  B := A.D
  grp := A.grp
  near := O
  loc := loc
  proj := fun _ => MonoidHom.id _
  cont := cont
  cont_proj := fun _ _ => tendsto_id
  onto := fun _ b => ⟨b,rfl⟩
  square := square

variable (T : Retained A O q M) (H : Γ →* Module.End R D)

/-- Cohomology of a retained local group upstairs. -/
abbrev At (v : I) := H1 ((H.comp (A.loc v)).comp (T.proj v)) (T.near v)

def restrict (v : I) : H1 (H.comp q) M →ₗ[R] T.At H v :=
  pullH (H.comp q) ((H.comp (A.loc v)).comp (T.proj v)) (T.loc v) (T.cont v)
    (fun b => congrArg H (T.square v b).symm)

def localInflate (v : I) : H1 (H.comp (A.loc v)) (O v) →ₗ[R] T.At H v :=
  pullH (H.comp (A.loc v)) ((H.comp (A.loc v)).comp (T.proj v)) (T.proj v)
    (T.cont_proj v) (fun _ => rfl)

theorem local_injective (v : I) : Function.Injective (T.localInflate H v) :=
  pullH_injective _ _ _ (T.cont_proj v) (fun _ => rfl) (T.onto v)

variable (U : J → Subgroup Λ) (P : ∀ v, Submodule R (H1 (H.comp (A.loc v)) (O v)))

/-- The full Selmer subgroup. This definition uses local maps and conditions
only, so it makes sense independently of the global generation hypothesis. -/
def subgroup : Submodule R (H1 (H.comp q) M) :=
  (⨅ v, ((P v).map (T.localInflate H v)).comap (T.restrict H v)) ⊓
    (⨅ j, LinearMap.ker (onSubgroup (H.comp q) M (U j)))

theorem mem_subgroup (y : H1 (H.comp q) M) :
    y ∈ T.subgroup H U P ↔
      (∀ v, T.restrict H v y ∈ (P v).map (T.localInflate H v)) ∧
      (∀ j, onSubgroup (H.comp q) M (U j) y = 0) := by
  rw [subgroup,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_iInf]
  rfl

end Retained

namespace Cover
variable {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V]
  {L : Γ →* Module.End S V} {U : J → Subgroup Λ}
  (Q : Cover q N M U) (G : Diagram A L N O) (T : Retained A O q M)
  (H : Γ →* Module.End R D) (P : ∀ v, Submodule R (H1 (H.comp (A.loc v)) (O v)))

/-- Global inflation commutes with every retained restriction. -/
theorem naturality (v : I) (x : H1 H N) :
    T.restrict H v (Q.inflate H x) =
      T.localInflate H v (GlobalTorsion.resH G H v x) := by
  obtain ⟨a,rfl⟩ := (boundaries H N).mkQ_surjective x
  let K := (H.comp (A.loc v)).comp (T.proj v)
  let b := pullZ H (H.comp q) q Q.cont (fun _ => rfl) a
  let z : cycles K (T.near v) := pullZ (H.comp q) K (T.loc v) (T.cont v)
    (fun g => congrArg H (T.square v g).symm) b
  let w : cycles K (T.near v) := pullZ (H.comp (A.loc v)) K (T.proj v) (T.cont_proj v)
    (fun _ => rfl) (GlobalTorsion.resZ G H v a)
  have h : z = w := Subtype.ext (funext fun g => congrArg a.val (T.square v g))
  exact congrArg (boundaries K (T.near v)).mkQ h

theorem mem_iff (x : H1 H N) :
    Q.inflate H x ∈ T.subgroup H U P ↔ x ∈ GlobalTorsion.Infinite G H P := by
  rw [T.mem_subgroup,GlobalTorsion.mem_infinite]
  constructor
  · rintro ⟨h,_⟩ v
    obtain ⟨w,hw,e⟩ := h v
    rw [Q.naturality G T H v x] at e
    exact (T.local_injective H v e) ▸ hw
  · intro h
    exact ⟨fun v => ⟨_,h v,(Q.naturality G T H v x).symm⟩,
      (Q.image_iff _).mp ⟨x,rfl⟩⟩

/-- Inflation restricted to the two Selmer subgroups. -/
def selMap : GlobalTorsion.Infinite G H P →ₗ[R] T.subgroup H U P :=
  ((Q.inflate H).domRestrict (GlobalTorsion.Infinite G H P)).codRestrict _
    (fun x => (Q.mem_iff G T H P x.val).mpr x.property)

theorem sel_injective : Function.Injective (Q.selMap G T H P) :=
  fun _ _ e => Subtype.ext (Q.injective H (congrArg Subtype.val e))

theorem sel_surjective : Function.Surjective (Q.selMap G T H P) := by
  intro y
  obtain ⟨x,hx⟩ := (Q.image_iff y.val).mpr ((T.mem_subgroup H U P y.val).mp y.property).2
  have h : x ∈ GlobalTorsion.Infinite G H P := by
    rw [← Q.mem_iff G T H P,hx]
    exact y.property
  exact ⟨⟨x,h⟩,Subtype.ext hx⟩

/-- The finite-site group on the quotient, realized inside ordinary
continuous cohomology of the full global group. -/
def equiv : GlobalTorsion.Infinite G H P ≃ₗ[R] T.subgroup H U P :=
  LinearEquiv.ofBijective (Q.selMap G T H P)
    ⟨Q.sel_injective G T H P,Q.sel_surjective G T H P⟩

theorem equiv_val (x : GlobalTorsion.Infinite G H P) :
    (Q.equiv G T H P x).val = Q.inflate H x.val := rfl

end Cover
end Selmer.AllPlaces

#print axioms Selmer.AllPlaces.Retained.local_injective
#print axioms Selmer.AllPlaces.Cover.naturality
#print axioms Selmer.AllPlaces.Cover.mem_iff
#print axioms Selmer.AllPlaces.Cover.sel_injective
#print axioms Selmer.AllPlaces.Cover.sel_surjective
#print axioms Selmer.AllPlaces.Cover.equiv
