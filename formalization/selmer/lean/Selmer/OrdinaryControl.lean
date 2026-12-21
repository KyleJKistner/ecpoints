import Selmer.FibreSubgroupLocal
import Selmer.GlobalTorsion

/-!
# Control for the ordinary positive complex

The ordinary finite condition uses all continuous cochains taking values
in a stable submodule U. The infinite condition uses a divisible stable
submodule W. Absence of invariants in the quotient by W lets us correct
a primitive by an element of W and descend it to the finite module.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage
open Filter Primitive Bar ContinuousFibre FibreSubgroup

variable {G R S D V : Type*} [Group G] [CommRing R] [CommRing S]
  [AddCommGroup D] [Module R D] [AddCommGroup V] [Module S V]
  {N : G → Filter G} {J : G →* Module.End R D} {L' : G →* Module.End S V}
  {r : R} {f : R →+* S}

/-- Conditions on the ordinary submodules and the infinite local group.
The only comparison between finite and infinite coefficients is on points. -/
def Ordinary (X : GlobalTorsion.Sequence f r L' J) (C : Positive L' N)
    (Pinf : Submodule R (H1 J N)) : Prop :=
  ∃ (mul : MulCont N) (act : LC₁ N L') (U : Submodule S V)
      (stable : ∀ g x, x ∈ U → L' g x ∈ U) (W : Submodule R D),
    C = Positive.ordinary mul act U stable ∧
    (∀ g y, y ∈ W → J g y ∈ W) ∧
    (∀ y ∈ W, ∃ z ∈ W, r • z = y) ∧
    (∀ y, (∀ g, J g y - y ∈ W) → y ∈ W) ∧
    (∀ x, X.i x ∈ W ↔ x ∈ U) ∧
    ∀ b : cycles J N, (boundaries J N).mkQ b ∈ Pinf ↔
      ∃ y, ∀ g, b.val g - d0 J y g ∈ W

namespace Ordinary

/-- A finite class has an ordinary representative precisely when a
single principal correction puts all its values in U. -/
theorem finite_test (mul : MulCont N) (act : LC₁ N L') (U : Submodule S V)
    (stable : ∀ g x, x ∈ U → L' g x ∈ U) (c : cycles L' N) :
    (boundaries L' N).mkQ c ∈ LinearMap.range (positiveMap (Positive.ordinary mul act U stable)) ↔
      ∃ x, ∀ g, c.val g - d0 L' x g ∈ U := by
  rw [mem_positiveImage]
  constructor
  · rintro ⟨a,ha,x,hx⟩
    refine ⟨x,fun g => ?_⟩
    rw [hx,Pi.sub_apply,sub_sub_cancel]
    exact (show a.val ∈ values1 U N from ha).2 g
  · rintro ⟨x,hx⟩
    let b : cycles L' N := ⟨d0 L' x,d0_lc act x,d1_d0 L' x⟩
    refine ⟨c-b,⟨(c-b).property.1,hx⟩,x,?_⟩
    rw [Submodule.coe_sub,sub_sub_cancel]

variable (X : GlobalTorsion.Sequence f r L' J)

/-- A primitive modulo W can be replaced by one in the image of X.i.
The replacement changes the principal cochain by a W-valued cochain. -/
theorem correct (U : Submodule S V) (W : Submodule R D)
    (stable : ∀ g y, y ∈ W → J g y ∈ W) (divide : ∀ y ∈ W, ∃ z ∈ W, r • z = y)
    (fixed : ∀ y, (∀ g, J g y - y ∈ W) → y ∈ W)
    (points : ∀ x, X.i x ∈ W ↔ x ∈ U) (c : G → V) :
    (∃ x, ∀ g, c g - d0 L' x g ∈ U) ↔ ∃ y, ∀ g, X.i (c g) - d0 J y g ∈ W := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨X.i x,fun g => ?_⟩
    have h := (points _).mpr (hx g)
    rw [map_sub,d0,map_sub,X.equivariant] at h
    exact h
  · rintro ⟨y,hy⟩
    have hr : r • y ∈ W := by
      apply fixed
      intro g
      have h := W.smul_mem r (hy g)
      rw [smul_sub,X.killed,zero_sub,d0,smul_sub,← map_smul] at h
      exact W.neg_mem_iff.mp h
    obtain ⟨z,hz,h⟩ := divide _ hr
    have hk : r • (y - z) = 0 := by rw [smul_sub,h,sub_self]
    obtain ⟨x,hx⟩ := (X.exactness _).mp hk
    refine ⟨x,fun g => (points _).mp ?_⟩
    rw [map_sub,d0,map_sub,X.equivariant,hx,map_sub]
    have hsum := W.add_mem (hy g) (W.sub_mem (stable g z hz) hz)
    convert hsum using 1
    unfold d0
    abel

/-- The local cohomology test and the inverse image comparison used by
the finite fibre and the global torsion equivalence. -/
theorem comparisons (C : Positive L' N) (Pinf : Submodule R (H1 J N))
    (h : Ordinary X C Pinf) :
    AtPlace C ∧ ∀ x, x ∈ LinearMap.range (positiveMap C) ↔ X.mapH N x ∈ Pinf := by
  obtain ⟨mul,act,U,stable,W,rfl,stableW,divide,fixed,points,test⟩ := h
  constructor
  · apply AtPlace.ordinary
    intro x hx
    apply (points x).mp
    apply fixed
    intro g
    rw [← X.equivariant,← map_sub]
    exact (points _).mpr (hx g)
  · intro x
    obtain ⟨c,rfl⟩ := (boundaries L' N).mkQ_surjective x
    rw [finite_test,X.mapH_mk,test]
    exact correct X U W stableW divide fixed points c.val

end Ordinary
end Selmer.KummerPreimage

#print axioms Selmer.KummerPreimage.Ordinary.finite_test
#print axioms Selmer.KummerPreimage.Ordinary.correct
#print axioms Selmer.KummerPreimage.Ordinary.comparisons
