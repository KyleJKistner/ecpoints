import MRField.Release.Selmer.ContinuousFibreDiagram
import MRField.Release.Selmer.Reduction

/-!
# The first cohomology of a continuous Selmer fibre

The Selmer subgroup is an intersection of inverse images inside ordinary
continuous global H¹. Its local conditions are the images on H¹ of the
positive inclusions. Projection of a fibre cocycle to its global component
always surjects onto this subgroup. Fullness on H⁰ and injectivity on H¹
at each place suffice for injectivity. The coefficient ring is arbitrary.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.FibreSubgroup
open Filter Primitive Bar Boundary ContinuousFibre

variable {S V G I : Type*} [CommRing S] [AddCommGroup V] [Module S V] [Group G]

section Cohomology

variable (L : G →* Module.End S V) (N : G → Filter G)

def principal : V →ₗ[S] (G → V) where
  toFun := d0 L
  map_add' x y := by funext g; simp only [d0,map_add,Pi.add_apply]; abel
  map_smul' r x := by funext g; simp [d0,smul_sub]

def coboundary : (G → V) →ₗ[S] (G → G → V) where
  toFun := d1 L
  map_add' x y := by funext g h; simp only [d1,map_add,Pi.add_apply]; abel
  map_smul' r x := by funext g h; simp [d1,smul_sub,smul_add]

/-- Continuous crossed homomorphisms for the action L. -/
def cycles : Submodule S (G → V) :=
  c1 S V N ⊓ LinearMap.ker (coboundary L)

def boundaries : Submodule S (cycles L N) :=
  (LinearMap.range (principal L)).comap (cycles L N).subtype

/-- Ordinary continuous first cohomology with discrete coefficients. -/
abbrev H1 := cycles L N ⧸ boundaries L N

variable {L N}

theorem class_eq (x y : cycles L N) :
    (boundaries L N).mkQ x = (boundaries L N).mkQ y ↔
    ∃ w, d0 L w = x.val - y.val :=
  Submodule.Quotient.eq _

theorem class_zero (x : cycles L N) :
    (boundaries L N).mkQ x = 0 ↔ ∃ w, d0 L w = x.val :=
  Submodule.Quotient.mk_eq_zero _

variable (P : Positive L N)

def positiveCycles : Submodule S (G → V) := cycles L N ⊓ P.u1

def forgetPositive : positiveCycles P →ₗ[S] cycles L N :=
  Submodule.inclusion (show positiveCycles P ≤ cycles L N from inf_le_left)

def positiveBoundaries : Submodule S (positiveCycles P) :=
  (P.u0.map (principal L)).comap (positiveCycles P).subtype

abbrev PositiveH1 := positiveCycles P ⧸ positiveBoundaries P

/-- Inclusion of the positive subcomplex, on first cohomology. -/
def positiveMap : PositiveH1 P →ₗ[S] H1 L N :=
  (positiveBoundaries P).liftQ ((boundaries L N).mkQ ∘ₗ forgetPositive P) (by
    rintro x ⟨w,_,hw⟩
    exact (class_zero (forgetPositive P x)).mpr ⟨w,hw⟩)

theorem mem_positiveImage (x : cycles L N) :
    (boundaries L N).mkQ x ∈ LinearMap.range (positiveMap P) ↔
      ∃ a : cycles L N, a.val ∈ P.u1 ∧ ∃ w, d0 L w = x.val - a.val := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨a,rfl⟩ := (positiveBoundaries P).mkQ_surjective y
    exact ⟨forgetPositive P a,a.property.2,(class_eq x (forgetPositive P a)).mp hy.symm⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨(positiveBoundaries P).mkQ ⟨a.val,a.property,ha⟩,((class_eq x a).mpr h).symm⟩

/-- In degree zero the inclusion already embeds the invariant submodule.
In degree one only injectivity is needed. -/
structure AtPlace : Prop where
  zero : ∀ w, d0 L w = 0 → w ∈ P.u0
  one : Function.Injective (positiveMap P)

end Cohomology

variable {A : Sites G I} {L : G →* Module.End S V} {N : G → Filter G}
  {O : ∀ v, A.D v → Filter (A.D v)} (F : Diagram A L N O)

/-- The two local comparison hypotheses for a specialized diagram. -/
def Local : Prop := ∀ v, AtPlace (F.pos v)

def restrictCycles (v : I) : cycles L N →ₗ[S] cycles (L.comp (A.loc v)) (O v) where
  toFun x := ⟨x.val ∘ A.loc v,F.res1 x.property.1 v,by
    change d1 (L.comp (A.loc v)) (x.val ∘ A.loc v) = 0
    have hx : d1 L x.val = 0 := x.property.2
    funext g h
    simpa only [d1,Function.comp_apply,MonoidHom.comp_apply,map_mul] using!
      congrFun (congrFun hx (A.loc v g)) (A.loc v h)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restriction (v : I) : H1 L N →ₗ[S] H1 (L.comp (A.loc v)) (O v) :=
  (boundaries L N).liftQ ((boundaries (L.comp (A.loc v)) (O v)).mkQ ∘ₗ restrictCycles F v) (by
    rintro x ⟨w,e⟩
    exact (class_zero (restrictCycles F v x)).mpr ⟨w,congrArg (· ∘ A.loc v) e⟩)

/-- Global classes satisfying every local cohomology condition. -/
def Sel : Submodule S (H1 L N) :=
  ⨅ v, (LinearMap.range (positiveMap (F.pos v))).comap (restriction F v)

theorem mem_Sel (x : H1 L N) :
    x ∈ Sel F ↔ ∀ v, restriction F v x ∈ LinearMap.range (positiveMap (F.pos v)) :=
  Submodule.mem_iInf _

namespace AtPlace
variable {P : Positive L N}

/-- Once a principal cocycle is positive, its given primitive is positive.
Injectivity first gives some positive primitive. Fullness applies to their
difference, which is invariant. -/
theorem primitive (h : AtPlace P) (w : V) (hw : d0 L w ∈ P.u1) : w ∈ P.u0 := by
  let x : positiveCycles P := ⟨_,⟨P.lc1 _ hw,d1_d0 L w⟩,hw⟩
  have hz : (positiveBoundaries P).mkQ x = 0 := by
    apply h.one
    rw [map_zero]
    exact (class_zero (forgetPositive P x)).mpr ⟨w,rfl⟩
  obtain ⟨u,hu,e⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
  have eq : d0 L (w - u) = 0 := by
    change principal L (w - u) = 0
    rw [map_sub,sub_eq_zero]
    exact e.symm
  exact (sub_add_cancel w u) ▸ P.u0.add_mem (h.zero _ eq) hu

theorem of_primitive (h : ∀ w, d0 L w ∈ P.u1 → w ∈ P.u0) : AtPlace P where
  zero w hw := h w (hw.symm ▸ P.u1.zero_mem)
  one := by
    intro x y e
    obtain ⟨a,rfl⟩ := (positiveBoundaries P).mkQ_surjective x
    obtain ⟨b,rfl⟩ := (positiveBoundaries P).mkQ_surjective y
    obtain ⟨w,hw⟩ := (class_eq (forgetPositive P a) (forgetPositive P b)).mp e
    have hw' : d0 L w ∈ P.u1 := by rw [hw]; exact P.u1.sub_mem a.property.2 b.property.2
    exact (Submodule.Quotient.eq _).mpr ⟨w,h w hw',hw⟩

end AtPlace

/-- Projection of the cycles of the fibre onto continuous global cycles. -/
def globalPart : LinearMap.ker F.differential₁ →ₗ[S] cycles L N where
  toFun y := ⟨y.val.val.1,((F.mem_X _).mp y.val.property).1,
    congrArg (fun t : F.Y => t.val.1) (LinearMap.mem_ker.mp y.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem correction (y : LinearMap.ker F.differential₁) (v : I) :
    y.val.val.1 ∘ A.loc v - y.val.val.2.1 v =
      d0 (L.comp (A.loc v)) (y.val.val.2.2 v) :=
  sub_eq_zero.mp (congrArg (fun t : F.Y => t.val.2.2 v) (LinearMap.mem_ker.mp y.property))

theorem global_mem (y : LinearMap.ker F.differential₁) :
    (boundaries L N).mkQ (globalPart F y) ∈ Sel F := by
  apply (mem_Sel F _).mpr
  intro v
  have hp := ((F.mem_X _).mp y.val.property).2 v
  apply (mem_positiveImage (F.pos v) (restrictCycles F v (globalPart F y))).mpr
  exact ⟨⟨_,(F.pos v).lc1 _ hp,
    congrArg (fun t : F.Y => t.val.2.1 v) (LinearMap.mem_ker.mp y.property)⟩,
    hp,y.val.val.2.2 v,(correction F y v).symm⟩

/-- A global cocycle in the Selmer subgroup admits a closed lift with
that exact global component. Choose a positive representative for each
restricted class and take the witnessing principal cochains as corrections. -/
theorem lift_cycle (x : cycles L N) (hx : (boundaries L N).mkQ x ∈ Sel F) :
    ∃ y : LinearMap.ker F.differential₁, globalPart F y = x := by
  have h := fun v => (mem_positiveImage (F.pos v) (restrictCycles F v x)).mp
    ((mem_Sel F _).mp hx v)
  choose a ha w hw using h
  let y : F.X := ⟨(x.val,fun v => (a v).val,w),(F.mem_X _).mpr ⟨x.property.1,ha⟩⟩
  have hy : F.differential₁ y = 0 := by
    refine Subtype.ext (Prod.ext x.property.2 (Prod.ext ?_ ?_))
    · exact funext fun v => (a v).property.2
    · exact funext fun v => sub_eq_zero.mpr (hw v).symm
  exact ⟨⟨y,hy⟩,rfl⟩

/-- If the global component is principal then its primitive minus the
correction is a primitive of the positive component at every place. -/
theorem lift_principal (h : Local F) (y : LinearMap.ker F.differential₁)
    (w : V) (e : d0 L w = (globalPart F y).val) :
    ∃ z : F.B, F.differential₀ z = y.val := by
  let u : I → V := fun v => w - y.val.val.2.2 v
  have du (v : I) : d0 (L.comp (A.loc v)) (u v) = y.val.val.2.1 v := by
    change principal (L.comp (A.loc v)) (w - y.val.val.2.2 v) = _
    rw [map_sub]
    change d0 L w ∘ A.loc v - d0 (L.comp (A.loc v)) (y.val.val.2.2 v) = _
    change d0 L w = y.val.val.1 at e
    rw [e,← correction F y v,sub_sub_cancel]
  have hu (v : I) : u v ∈ (F.pos v).u0 := by
    apply (h v).primitive
    rw [du]
    exact ((F.mem_X _).mp y.val.property).2 v
  exact ⟨⟨(w,u),(F.mem_B _).mpr hu⟩,
    Subtype.ext (Prod.ext e (Prod.ext (funext du)
      (funext fun v => sub_sub_cancel w (y.val.val.2.2 v))))⟩

section Descent
variable {B X Y M : Type*} [AddCommGroup B] [AddCommGroup X]
  [AddCommGroup Y] [AddCommGroup M] [Module S B] [Module S X] [Module S Y] [Module S M]
  {a : B →ₗ[S] X} {b : X →ₗ[S] Y}

def cycleClass (a : B →ₗ[S] X) (b : X →ₗ[S] Y) :
    LinearMap.ker b →ₗ[S] Reduction.Cohomology a b :=
  ((LinearMap.range a).comap (LinearMap.ker b).subtype).mkQ

variable (p : LinearMap.ker b →ₗ[S] M)
  (hp : ∀ y : LinearMap.ker b, ∀ z, a z = y.val → p y = 0)

private def descend : Reduction.Cohomology a b →ₗ[S] M :=
  ((LinearMap.range a).comap (LinearMap.ker b).subtype).liftQ p (by
    rintro y ⟨z,hz⟩
    exact hp y z hz)

private theorem descend_surjective (hs : Function.Surjective p) :
    Function.Surjective (descend p hp) := by
  intro z
  obtain ⟨y,rfl⟩ := hs z
  exact ⟨cycleClass a b y,rfl⟩

private theorem descend_injective
    (hi : ∀ y : LinearMap.ker b, p y = 0 → ∃ z, a z = y.val) :
    Function.Injective (descend p hp) := by
  intro x y e
  let U := (LinearMap.range a).comap (LinearMap.ker b).subtype
  obtain ⟨u,rfl⟩ := U.mkQ_surjective x
  obtain ⟨v,rfl⟩ := U.mkQ_surjective y
  change p u = p v at e
  exact (Submodule.Quotient.eq U).mpr (hi (u-v) (by rw [map_sub,e,sub_self]))

end Descent

def toSel : LinearMap.ker F.differential₁ →ₗ[S] Sel F :=
  ((boundaries L N).mkQ ∘ₗ globalPart F).codRestrict (Sel F) (global_mem F)

private theorem toSel_zero (y : LinearMap.ker F.differential₁) (z : F.B)
    (hz : F.differential₀ z = y.val) : toSel F y = 0 :=
  Subtype.ext ((class_zero (globalPart F y)).mpr
    ⟨z.val.1,congrArg (fun t : F.X => t.val.1) hz⟩)

/-- Forget the positive components and corrections of a fibre class. -/
def projection : Reduction.Cohomology F.differential₀ F.differential₁ →ₗ[S] Sel F :=
  descend (toSel F) (toSel_zero F)

theorem projection_surjective : Function.Surjective (projection F) := by
  apply descend_surjective (toSel F) (toSel_zero F)
  intro z
  obtain ⟨x,hx⟩ := (boundaries L N).mkQ_surjective z.val
  obtain ⟨y,hy⟩ := lift_cycle F x (hx.symm ▸ z.property)
  exact ⟨y,Subtype.ext ((congrArg (boundaries L N).mkQ hy).trans hx)⟩

theorem projection_injective (h : Local F) : Function.Injective (projection F) := by
  apply descend_injective (toSel F) (toSel_zero F)
  intro y e
  obtain ⟨w,hw⟩ := (class_zero (globalPart F y)).mp (congrArg Subtype.val e)
  exact lift_principal F h y w hw

/-- The H¹ comparison in the specialized continuous Selmer complex. -/
def equiv (h : Local F) :
    Reduction.Cohomology F.differential₀ F.differential₁ ≃ₗ[S] Sel F :=
  LinearEquiv.ofBijective (projection F) ⟨projection_injective F h,projection_surjective F⟩

theorem equiv_mk (h : Local F) (y : LinearMap.ker F.differential₁) :
    (equiv F h (cycleClass F.differential₀ F.differential₁ y)).val =
      (boundaries L N).mkQ (globalPart F y) := rfl

end Selmer.FibreSubgroup

#print axioms Selmer.FibreSubgroup.mem_positiveImage
#print axioms Selmer.FibreSubgroup.AtPlace.of_primitive
#print axioms Selmer.FibreSubgroup.lift_cycle
#print axioms Selmer.FibreSubgroup.lift_principal
#print axioms Selmer.FibreSubgroup.projection_surjective
#print axioms Selmer.FibreSubgroup.projection_injective
#print axioms Selmer.FibreSubgroup.equiv
#print axioms Selmer.FibreSubgroup.equiv_mk
