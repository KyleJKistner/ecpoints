import Selmer.KummerControlIntegral

/-!
# Control at every finite local level

When a lifted positive cocycle is principal modulo π^m, divide its
difference from that principal cocycle in the integral lattice.
Saturation places the resulting integral class back in the Kummer
subgroup. The presentation relations and H⁰ vanishing recover both
the primitive and the relation in the reduced two-term complex.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerControl
open Filter Primitive Bar ContinuousFibre FibreSubgroup

variable {R T G X Y : Type*} [CommRing R] [AddCommGroup T] [Module R T] [Group G]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  {π : R} {L : G →* Module.End R T} {N : G → Filter G}
  {P : Submodule R (H π L N)} {A : Lattice π L N} {D : Presentation P X Y}

namespace Presentation.Lift
variable (U : D.Lift A)

/-- A relation in degree one and its primitive lift together, with
the same integral source element s in the two equations. -/
theorem congruence (m : ℕ) (y : Y) (x : T)
    (h : ∀ g, ∃ t, (U.b y).val g - d0 L x g = π ^ m • t) :
    ∃ (s : X) (v : Y) (w : T), y - D.d s = π ^ m • v ∧
      U.a s - x = π ^ m • w := by
  obtain ⟨c,hc⟩ := A.divide m (U.b y - A.delta x) h
  let q := (B π L N).mkQ
  have eq : (D.gen y).val = π ^ m • q c := by
    have e := congrArg q hc
    rw [map_sub,map_smul,A.principal_zero,sub_zero,U.represents] at e
    exact e
  have mem := D.saturated_pow m (q c) (eq ▸ (D.gen y).property)
  obtain ⟨v,hv⟩ := D.onto ⟨q c,mem⟩
  have rel : D.gen (y - π ^ m • v) = 0 := by
    rw [map_sub,map_smul,hv,sub_eq_zero]
    exact Subtype.ext eq
  obtain ⟨s,hs⟩ := D.relations _ rel
  obtain ⟨w,hw⟩ := (A.kernel (c - U.b v)).mp (by
    rw [map_sub,U.represents,hv,sub_eq_zero])
  refine ⟨s,v,w,by rw [hs,sub_sub_cancel],A.injective ?_⟩
  rw [map_sub,U.chain,hs,map_sub,map_smul,map_smul,hw,smul_sub,← hc]
  abel

end Presentation.Lift

variable {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V]
  {L' : G →* Module.End S V} {m : ℕ}

/-- A quotient representation, allowing independent models for the
coefficient ring S and the reduced representation V. -/
structure Level (π : R) (m : ℕ) (L : G →* Module.End R T) (L' : G →* Module.End S V) where
  ρ : R →+* S
  surj : Function.Surjective ρ
  p : T →+ V
  onto : Function.Surjective p
  kernel : ∀ x, p x = 0 ↔ ∃ z, x = π ^ m • z
  smul : ∀ r x, p (r • x) = ρ r • p x
  act : ∀ g x, p (L g x) = L' g (p x)

namespace Level
variable (Q : Level π m L L')

theorem killed (t : T) : Q.p (π ^ m • t) = 0 := (Q.kernel _).mpr ⟨t,rfl⟩

theorem principal_map (x : T) : Q.p ∘ d0 L x = d0 L' (Q.p x) := by
  funext g
  simp only [Function.comp_apply,d0,map_sub,Q.act]

theorem continuous (c : G → T) (hc : c ∈ adic π N) : LC₁ N (Q.p ∘ c) := by
  intro g
  apply (hc g m).mono
  rintro j ⟨x,hx⟩
  exact sub_eq_zero.mp ((map_sub Q.p _ _).symm.trans ((Q.kernel _).mpr ⟨x,hx⟩))

theorem closed (z : Z π L N) : d1 L' (Q.p ∘ z.val) = 0 := by
  have hz : d1 L z.val = 0 := z.property.2
  funext g h
  have eq := congrArg Q.p (congrFun (congrFun hz g) h)
  simpa only [Function.comp_apply,d1,map_add,map_sub,Q.act,Pi.zero_apply,map_zero] using eq

def mapZ (N : G → Filter G) : Z π L N →+ cycles L' N where
  toFun c := ⟨Q.p ∘ c.val,Q.continuous c.val c.property.1,Q.closed c⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero Q.p)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add Q.p _ _)

def mapH (N : G → Filter G) : H π L N →+ H1 L' N :=
  QuotientAddGroup.lift (B π L N).toAddSubgroup
    ((boundaries L' N).mkQ.toAddMonoidHom.comp (Q.mapZ N)) (by
      rintro c ⟨x,hx⟩
      apply (class_zero (Q.mapZ N c)).mpr
      change d0 L x = c.val at hx
      exact ⟨Q.p x,by rw [← Q.principal_map,hx]; rfl⟩)

theorem mapH_apply (c : Z π L N) :
    Q.mapH N ((B π L N).mkQ c) = (boundaries L' N).mkQ (Q.mapZ N c) := rfl

theorem mapH_smul (r : R) (c : H π L N) : Q.mapH N (r • c) = Q.ρ r • Q.mapH N c := by
  obtain ⟨z,rfl⟩ := (B π L N).mkQ_surjective c
  rw [← map_smul,Q.mapH_apply,Q.mapH_apply,← map_smul]
  exact congrArg _ (Subtype.ext (funext fun g => Q.smul r (z.val g)))

/-- The kernel of integral reduction is precisely π^m times integral H¹. -/
theorem mapH_kernel (A : Lattice π L N) (c : H π L N) :
    Q.mapH N c = 0 ↔ ∃ z, c = π ^ m • z := by
  constructor
  · obtain ⟨z,rfl⟩ := (B π L N).mkQ_surjective c
    rw [Q.mapH_apply,class_zero]
    rintro ⟨u,hu⟩
    obtain ⟨x,rfl⟩ := Q.onto u
    obtain ⟨w,hw⟩ := A.divide m (z - A.delta x) (by
      intro g
      apply (Q.kernel _).mp
      change Q.p (z.val g - d0 L x g) = 0
      rw [map_sub,sub_eq_zero]
      exact congrFun (hu.symm.trans (Q.principal_map x).symm) g)
    refine ⟨(B π L N).mkQ w,?_⟩
    rw [← map_smul,← hw,map_sub,A.principal_zero,sub_zero]
  · rintro ⟨z,rfl⟩
    obtain ⟨w,rfl⟩ := (B π L N).mkQ_surjective z
    rw [← map_smul,Q.mapH_apply]
    have e : Q.mapZ N (π ^ m • w) = 0 := Subtype.ext (funext fun g => Q.killed (w.val g))
    rw [e,map_zero]

end Level

namespace Presentation.Lift

variable (U : D.Lift A) (Q : Level π m L L')

include U Q in
/-- A test usable for independently built positive diagrams. The two
hypotheses compare only the degreewise images of integral cochains. -/
theorem atPlace_of_images (C : Positive L' N)
    (zero : ∀ s, Q.p (U.a s) ∈ C.u0)
    (one : ∀ c ∈ C.u1, ∃ y, Q.p ∘ (U.b y).val = c) : AtPlace C := by
  apply AtPlace.of_primitive
  intro u hu
  obtain ⟨x,rfl⟩ := Q.onto u
  obtain ⟨y,hy⟩ := one _ hu
  obtain ⟨s,_,w,_,hw⟩ := U.congruence m y x (by
    intro g
    apply (Q.kernel _).mp
    rw [map_sub,sub_eq_zero]
    exact congrFun (hy.trans (Q.principal_map x).symm) g)
  have e := (Q.kernel _).mpr ⟨w,hw⟩
  rw [map_sub,sub_eq_zero] at e
  rw [← e]
  exact zero s

/-- Reduce both terms directly, without any comparison assumption on
finite-level cohomology or any chosen basis over the target ring. -/
def positive : Positive L' N where
  u0 := {
    carrier := {x | ∃ s, Q.p (U.a s) = x}
    zero_mem' := ⟨0,by rw [map_zero,map_zero]⟩
    add_mem' := by rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩; exact ⟨s+t,by rw [map_add,map_add]⟩
    smul_mem' := by
      rintro r _ ⟨s,rfl⟩
      obtain ⟨a,rfl⟩ := Q.surj r
      exact ⟨a • s,by rw [map_smul,Q.smul]⟩ }
  u1 := {
    carrier := {c | ∃ y, Q.p ∘ (U.b y).val = c}
    zero_mem' := ⟨0,by rw [map_zero]; exact funext fun _ => map_zero Q.p⟩
    add_mem' := by
      rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
      exact ⟨s+t,by rw [map_add]; exact funext fun _ => map_add Q.p _ _⟩
    smul_mem' := by
      rintro r _ ⟨s,rfl⟩
      obtain ⟨a,rfl⟩ := Q.surj r
      exact ⟨a • s,by rw [map_smul]; exact funext fun _ => Q.smul _ _⟩ }
  u2 := ⊥
  u3 := ⊥
  lc1 := by rintro _ ⟨y,rfl⟩; exact Q.continuous _ (U.b y).property.1
  lc2 := by
    intro z hz
    rw [(Submodule.mem_bot S).mp hz]
    exact (c2 S V N).zero_mem
  lc3 := by
    intro z hz
    rw [(Submodule.mem_bot S).mp hz]
    exact (c3 S V N).zero_mem
  low := by
    rintro _ ⟨x,rfl⟩
    exact ⟨D.d x,by rw [← U.chain]; exact Q.principal_map _⟩
  mid := by
    rintro _ ⟨y,rfl⟩
    exact (Submodule.mem_bot S).mpr (Q.closed (U.b y))
  high := by
    intro z hz
    rw [(Submodule.mem_bot S).mp hz]
    apply (Submodule.mem_bot S).mpr
    funext g h i
    simp [d2]

theorem atPlace : AtPlace (U.positive Q) :=
  U.atPlace_of_images Q _ (fun x => ⟨x,rfl⟩) (fun _ h => h)

/-- Identify the positive image in the full finite cohomology group
with the reduction of the integral Kummer subgroup. -/
theorem image (x : H1 L' N) :
    x ∈ LinearMap.range (positiveMap (U.positive Q)) ↔ ∃ z ∈ P, Q.mapH N z = x := by
  obtain ⟨c,rfl⟩ := (boundaries L' N).mkQ_surjective x
  rw [mem_positiveImage]
  constructor
  · rintro ⟨a,⟨y,hy⟩,e⟩
    refine ⟨(D.gen y).val,(D.gen y).property,?_⟩
    have eq : Q.mapZ N (U.b y) = a := Subtype.ext hy
    rw [← U.represents,Q.mapH_apply,eq]
    exact ((class_eq c a).mpr e).symm
  · rintro ⟨z,hz,h⟩
    obtain ⟨y,hy⟩ := D.onto ⟨z,hz⟩
    have e : (B π L N).mkQ (U.b y) = z := (U.represents y).trans (congrArg Subtype.val hy)
    rw [← e,Q.mapH_apply] at h
    exact ⟨Q.mapZ N (U.b y),⟨y,rfl⟩,(class_eq _ _).mp h.symm⟩

end Presentation.Lift
end Selmer.KummerControl

#print axioms Selmer.KummerControl.Presentation.Lift.congruence
#print axioms Selmer.KummerControl.Level.mapH_kernel
#print axioms Selmer.KummerControl.Presentation.Lift.atPlace_of_images
#print axioms Selmer.KummerControl.Presentation.Lift.atPlace
#print axioms Selmer.KummerControl.Presentation.Lift.image
