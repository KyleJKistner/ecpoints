import Selmer.GlobalTorsionCocycle
import Selmer.FibreSubgroup
import Selmer.Duality

/-!
# Selmer control for a finite specialization

The map on continuous H¹ induced by V ↪ D identifies H¹(V) with H¹(D)[r]
when D is r-divisible and D has no global invariants. At local places there
may be invariants. Only the inverse image description of each local condition
is required to restrict the global equivalence to Selmer groups.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.GlobalTorsion
open Filter Primitive Bar Boundary ContinuousFibre FibreSubgroup Duality

variable {R S V D G I : Type*} [CommRing R] [CommRing S]
  [AddCommGroup V] [Module S V] [AddCommGroup D] [Module R D] [Group G]
  {f : R →+* S} {r : R} {L : G →* Module.End S V}
  {H : G →* Module.End R D} {N : G → Filter G}

namespace Sequence
variable (X : Sequence f r L H)

/-- Coefficient inclusion applied pointwise. -/
def mapZ (N : G → Filter G) : cycles L N →+ cycles H N where
  toFun a := ⟨X.i ∘ a.val,(X.lc_iff _).mpr a.property.1,(X.closed_iff _).mpr a.property.2⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero X.i)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add X.i _ _)

/-- The coefficient map on H¹, defined without a fixed vector hypothesis.
It can therefore be used over every local group as well as globally. -/
def mapH (N : G → Filter G) : H1 L N →+ H1 H N :=
  QuotientAddGroup.lift (boundaries L N).toAddSubgroup
    ((boundaries H N).mkQ.toAddMonoidHom.comp (X.mapZ N)) (by
      rintro a ⟨x,hx⟩
      change d0 L x = a.val at hx
      apply (class_zero (X.mapZ N a)).mpr
      exact ⟨X.i x,by change d0 H (X.i x) = X.i ∘ a.val; rw [← X.map_d0,hx]⟩)

theorem mapH_mk (a : cycles L N) :
    X.mapH N ((boundaries L N).mkQ a) = (boundaries H N).mkQ (X.mapZ N a) := rfl

theorem mapH_smul (t : R) (x : H1 L N) :
    X.mapH N (f t • x) = t • X.mapH N x := by
  obtain ⟨a,rfl⟩ := (boundaries L N).mkQ_surjective x
  rw [← map_smul,X.mapH_mk,X.mapH_mk,← map_smul]
  exact congrArg _ (Subtype.ext (funext fun g => X.scalar t (a.val g)))

theorem mapH_killed (x : H1 L N) : r • X.mapH N x = 0 := by
  obtain ⟨a,rfl⟩ := (boundaries L N).mkQ_surjective x
  have h : r • X.mapZ N a = 0 := Subtype.ext (funext fun g => X.killed (a.val g))
  rw [X.mapH_mk,← map_smul,h,map_zero]

theorem mapH_injective (fixed : ∀ y, (∀ g, H g y = y) → y = 0) :
    Function.Injective (X.mapH N) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨a,rfl⟩ := (boundaries L N).mkQ_surjective x
  rw [X.mapH_mk,class_zero,class_zero]
  exact (X.principal_iff fixed a.val).mp

theorem mapH_image (act : Orbits H N) (y : H1 H N) :
    (∃ x, X.mapH N x = y) ↔ r • y = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    exact X.mapH_killed x
  · obtain ⟨b,rfl⟩ := (boundaries H N).mkQ_surjective y
    rw [← map_smul,class_zero]
    intro torsion
    obtain ⟨a,ha,closed,h⟩ := X.lift act b.val b.property.1 b.property.2 torsion
    let z : cycles L N := ⟨a,ha,closed⟩
    exact ⟨(boundaries L N).mkQ z,((class_eq b (X.mapZ N z)).mpr h).symm⟩

variable (act : Orbits H N) (fixed : ∀ y, (∀ g, H g y = y) → y = 0)

/-- The continuous global comparison H¹(V) ≃ H¹(D)[r]. -/
def equiv : H1 L N ≃+ Torsion (H1 H N) r :=
  AddEquiv.ofBijective ((X.mapH N).codRestrict (Torsion (H1 H N) r).toAddSubgroup
    (fun x => X.mapH_killed x)) (by
      constructor
      · exact fun _ _ h => X.mapH_injective fixed (congrArg Subtype.val h)
      · intro y
        obtain ⟨x,hx⟩ := (X.mapH_image act y.val).mpr y.property
        exact ⟨x,Subtype.ext hx⟩)

theorem equiv_smul (t : R) (x : H1 L N) :
    X.equiv act fixed (f t • x) = t • X.equiv act fixed x :=
  Subtype.ext (X.mapH_smul t x)

end Sequence


variable {A : Sites G I} {O : ∀ v, A.D v → Filter (A.D v)}

section InfiniteLevel
variable (F : Diagram A L N O) (H : G →* Module.End R D)

/-- Restrict the infinite coefficients using just the continuity of the
place maps. No finite image condition on the action on D is needed. -/
def resZ (v : I) : cycles H N →ₗ[R] cycles (H.comp (A.loc v)) (O v) where
  toFun a := ⟨a.val ∘ A.loc v,fun g => (F.loc v g).eventually
    ((show LC₁ N a.val from a.property.1) (A.loc v g)),by
      change d1 (H.comp (A.loc v)) (a.val ∘ A.loc v) = 0
      have h : d1 H a.val = 0 := a.property.2
      funext g j
      simpa only [d1,Function.comp_apply,MonoidHom.comp_apply,map_mul] using
        congrFun (congrFun h (A.loc v g)) (A.loc v j)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def resH (v : I) : H1 H N →ₗ[R] H1 (H.comp (A.loc v)) (O v) :=
  (boundaries H N).liftQ ((boundaries (H.comp (A.loc v)) (O v)).mkQ ∘ₗ resZ F H v) (by
    rintro a ⟨x,e⟩
    exact (class_zero (resZ F H v a)).mpr ⟨x,congrArg (· ∘ A.loc v) e⟩)

/-- Infinite Selmer group, with local conditions P on continuous cohomology. -/
def Infinite (P : ∀ v, Submodule R (H1 (H.comp (A.loc v)) (O v))) :
    Submodule R (H1 H N) := ⨅ v, (P v).comap (resH F H v)

theorem mem_infinite (P : ∀ v, Submodule R (H1 (H.comp (A.loc v)) (O v)))
    (y : H1 H N) : y ∈ Infinite F H P ↔ ∀ v, resH F H v y ∈ P v :=
  Submodule.mem_iInf _

end InfiniteLevel

namespace Sequence
variable (X : Sequence f r L H) (F : Diagram A L N O)
  (P : ∀ v, Submodule R (H1 (H.comp (A.loc v)) (O v)))

/-- Local compatibility is tested on all local classes. In particular
the local map to D-cohomology need not be injective. -/
def Preimage : Prop :=
  ∀ v x, x ∈ LinearMap.range (positiveMap (F.pos v)) ↔
    (X.restrict (A.loc v)).mapH (O v) x ∈ P v

theorem naturality (v : I) (x : H1 L N) :
    resH F H v (X.mapH N x) = (X.restrict (A.loc v)).mapH (O v) (restriction F v x) := by
  obtain ⟨a,rfl⟩ := (boundaries L N).mkQ_surjective x
  rfl

theorem sel_iff (pre : X.Preimage F P) (x : H1 L N) :
    x ∈ Sel F ↔ X.mapH N x ∈ Infinite F H P := by
  rw [mem_Sel,mem_infinite]
  exact forall_congr' fun v => by rw [X.naturality]; exact pre v _

variable (act : Orbits H N) (fixed : ∀ y, (∀ g, H g y = y) → y = 0)
  (pre : X.Preimage F P)

/-- Restrict the map on H¹ to the global Selmer subgroup. -/
def selMap : Sel F →+ Torsion (Infinite F H P) r where
  toFun x := ⟨⟨X.mapH N x.val,(X.sel_iff F P pre x.val).mp x.property⟩,
    Subtype.ext (X.mapH_killed x.val)⟩
  map_zero' := Subtype.ext (Subtype.ext (map_zero (X.mapH N)))
  map_add' _ _ := Subtype.ext (Subtype.ext (map_add (X.mapH N) _ _))

/-- The global Selmer comparison. To specialize to level a take r = π^a. -/
def selEquiv : Sel F ≃+ Torsion (Infinite F H P) r :=
  AddEquiv.ofBijective (X.selMap F P pre) (by
    constructor
    · intro x y h
      exact Subtype.ext (X.mapH_injective fixed (congrArg (fun z => z.val.val) h))
    · intro y
      have hy : r • y.val.val = 0 := congrArg Subtype.val
        (show r • y.val = 0 from y.property)
      obtain ⟨x,hx⟩ := (X.mapH_image act y.val.val).mpr hy
      have h : x ∈ Sel F := by
        rw [X.sel_iff F P pre,hx]
        exact y.val.property
      exact ⟨⟨x,h⟩,Subtype.ext (Subtype.ext hx)⟩)

theorem selEquiv_val (x : Sel F) :
    (X.selEquiv F P act fixed pre x).val.val = X.mapH N x.val := rfl

/-- Equivariance in the form used in Duality.specialization. -/
theorem selEquiv_smul (t : R) (x : Sel F) :
    X.selEquiv F P act fixed pre (f t • x) = t • X.selEquiv F P act fixed pre x :=
  Subtype.ext (Subtype.ext (X.mapH_smul t x.val))

end Sequence
end Selmer.GlobalTorsion

#print axioms Selmer.GlobalTorsion.Sequence.mapH_image
#print axioms Selmer.GlobalTorsion.Sequence.equiv
#print axioms Selmer.GlobalTorsion.Sequence.equiv_smul
#print axioms Selmer.GlobalTorsion.Sequence.naturality
#print axioms Selmer.GlobalTorsion.Sequence.sel_iff
#print axioms Selmer.GlobalTorsion.Sequence.selEquiv
#print axioms Selmer.GlobalTorsion.Sequence.selEquiv_smul
