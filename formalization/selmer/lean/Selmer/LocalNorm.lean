import Selmer.Boundary
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The local norm defect in cyclic degree p

A is the group of geometric points of E and B that of a restriction of
scalars. N is the sum, i the diagonal, and s is the cyclic shift minus
one. We work with explicit representatives in B. This lets us test the
intersection of the two Kummer images even in the presence of local
torsion. No finiteness, reduction or unramified hypothesis is used.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.LocalNorm

variable {G A B : Type*} [Group G] [AddCommGroup A] [AddCommGroup B]

def fixed {M : Type*} [AddCommGroup M] (L : G →* AddMonoid.End M) :
    AddSubgroup M where
  carrier := {x | ∀ g, L g x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun hx hy g => by rw [map_add,hx g,hy g]
  neg_mem' := fun hx g => by rw [map_neg,hx g]

structure Data (G A B : Type*) [Group G] [AddCommGroup A] [AddCommGroup B] where
  p : ℕ
  L : G →* AddMonoid.End A
  H : G →* AddMonoid.End B
  i : A →+ B
  N : B →+ A
  s : B →+ B
  norm_diag : ∀ x, N (i x) = p • x
  shift_diag : ∀ x, s (i x) = 0
  norm_eqv : ∀ g x, N (H g x) = L g (N x)
  shift_eqv : ∀ g x, s (H g x) = H g (s x)
  divide : ∀ x : A, ∃ y, p • y = x

namespace Data
variable (D : Data G A B)

def boundary : B →+ (G → B) where
  toFun y g := D.H g y - y
  map_zero' := by ext g; simp
  map_add' u v := by ext g; simp; abel

def norm : fixed D.H →+ fixed D.L where
  toFun r := ⟨D.N r.val, fun g => by rw [← D.norm_eqv,r.property g]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

def lift (P : fixed D.L) := D.i (D.divide P.val).choose
theorem N_lift (P : fixed D.L) : D.N (D.lift P) = P.val :=
  (D.norm_diag _).trans (D.divide P.val).choose_spec
theorem s_lift (P : fixed D.L) : D.s (D.lift P) = 0 := D.shift_diag _

def torsion : AddSubgroup B := D.N.ker ⊓ D.s.ker
def boundaries := D.torsion.map D.boundary
abbrev ambient := (G → B) ⧸ D.boundaries

theorem in_torsion (P : fixed D.L) (g : G) :
    D.boundary (D.lift P) g ∈ D.torsion := by
  change D.N (D.H g (D.lift P) - D.lift P) = 0 ∧
    D.s (D.H g (D.lift P) - D.lift P) = 0
  rw [map_sub,map_sub,D.norm_eqv,D.shift_eqv,D.N_lift,D.s_lift,P.property g,
    map_zero,sub_self,sub_self]
  trivial

theorem crossed (P : fixed D.L) (g h : G) :
    D.boundary (D.lift P) (g*h) =
      D.boundary (D.lift P) g + D.H g (D.boundary (D.lift P) h) := by
  simp only [boundary, AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_mul,
    map_sub]
  change D.H g (D.H h (D.lift P)) - D.lift P = _
  abel

def cls : B →+ D.ambient := (QuotientAddGroup.mk' D.boundaries).comp D.boundary

theorem exact_cls (z : B) : D.cls z = 0 ↔ ∃ w ∈ D.torsion, D.boundary w = D.boundary z :=
  QuotientAddGroup.eq_zero_iff _

theorem cls_eq {x y : B} (n : D.N x = D.N y) (s : D.s x = D.s y) :
    D.cls x = D.cls y := by
  rw [← sub_eq_zero,← map_sub,D.exact_cls]
  exact ⟨x-y,⟨show D.N (x-y) = 0 by rw [map_sub,n,sub_self],
    show D.s (x-y) = 0 by rw [map_sub,s,sub_self]⟩,rfl⟩

def kummer : fixed D.L →+ D.ambient where
  toFun P := D.cls (D.lift P)
  map_zero' := by
    rw [← map_zero D.cls]
    exact D.cls_eq (by rw [D.N_lift,map_zero]; rfl) (by rw [D.s_lift,map_zero])
  map_add' P Q := by
    rw [← map_add]
    exact D.cls_eq (by rw [D.N_lift,map_add,D.N_lift,D.N_lift]; rfl)
      (by rw [D.s_lift,map_add,D.s_lift,D.s_lift,add_zero])

def dividingPoints : AddSubgroup B := D.N.ker ⊓ (fixed D.H).comap D.s
def twist := D.dividingPoints.map D.cls


theorem zero_of_fixed (r : fixed D.H) : D.cls r.val = 0 := by
  have e : D.boundary r.val = 0 := funext fun g => sub_eq_zero.mpr (r.property g)
  exact (D.exact_cls _).mpr ⟨0,D.torsion.zero_mem,(map_zero _).trans e.symm⟩

theorem local_test (P : fixed D.L) : D.kummer P ∈ D.twist ↔ P ∈ D.norm.range := by
  constructor
  · rintro ⟨y,hy,e⟩
    change D.cls y = D.cls (D.lift P) at e
    have fix : D.cls (D.lift P - y) = 0 := by rw [map_sub,e,sub_self]
    obtain ⟨w,hw,h⟩ := (D.exact_cls _).mp fix
    have fixedPt : D.lift P - y - w ∈ fixed D.H := by
      have hx : D.boundary (D.lift P - y - w) = 0 := by rw [map_sub,h,sub_self]
      intro g
      exact sub_eq_zero.mp (congrFun hx g)
    refine ⟨⟨_,fixedPt⟩,Subtype.ext ?_⟩
    change D.N (D.lift P - y - w) = P.val
    rw [map_sub,map_sub,D.N_lift,show D.N y = 0 from hy.1,
      show D.N w = 0 from hw.1,sub_zero,sub_zero]
  · rintro ⟨r,rfl⟩
    refine ⟨D.lift (D.norm r) - r.val,⟨?_,?_⟩,?_⟩
    · change D.N (D.lift (D.norm r) - r.val) = 0
      rw [map_sub,D.N_lift]
      exact sub_self _
    · change D.s (D.lift (D.norm r) - r.val) ∈ fixed D.H
      rw [map_sub,D.s_lift,zero_sub]
      intro g
      rw [map_neg,← D.shift_eqv,r.property g]
    · rw [map_sub,D.zero_of_fixed,sub_zero]
      rfl

theorem intersection :
    D.kummer.range ⊓ D.twist = D.norm.range.map D.kummer := by
  ext z
  constructor
  · rintro ⟨⟨P,rfl⟩,h⟩
    exact ⟨P,(D.local_test P).mp h,rfl⟩
  · rintro ⟨P,h,rfl⟩
    exact ⟨⟨P,rfl⟩,(D.local_test P).mpr h⟩

/-- The image of U in the quotient by W. -/
def defect := (QuotientAddGroup.mk' D.twist).comp D.kummer

theorem defect_kernel : D.defect.ker = D.norm.range := by
  ext P
  exact (QuotientAddGroup.eq_zero_iff (N := D.twist) (D.kummer P)).trans (D.local_test P)

def normEquiv : (fixed D.L ⧸ D.norm.range) ≃+ D.defect.range := by
  rw [← D.defect_kernel]
  exact QuotientAddGroup.quotientKerEquivRange D.defect

end Data
end Selmer.LocalNorm

#print axioms Selmer.LocalNorm.Data.crossed
#print axioms Selmer.LocalNorm.Data.local_test
#print axioms Selmer.LocalNorm.Data.intersection
#print axioms Selmer.LocalNorm.Data.normEquiv

