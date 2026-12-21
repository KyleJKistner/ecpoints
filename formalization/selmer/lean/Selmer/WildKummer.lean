import Selmer.WildReduction

/-!
# Divisibility of geometric Kummer classes

The geometric points need no action by the completed coefficient ring.
Their principality condition initially defines only an additive subgroup.
Division of a geometric primitive gives a divisible subgroup of H¹.
To identify it with the ordinary submodule it suffices to test the
residual ordinary classes.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Wild
open Filter Primitive Bar ContinuousFibre FibreSubgroup

variable {G R D A : Type*} [Group G] [CommRing R] [AddCommGroup D] [Module R D]
  [AddCommGroup A] {J : G →* Module.End R D} {M : G →* AddMonoid.End A}
  {N : G → Filter G} {π : R} {E : Embedding J M} {W : Submodule R D}

/-- The additive subgroup defined by actual geometric primitives. -/
def kummer (E : Embedding J M) (N : G → Filter G) : AddSubgroup (H1 J N) where
  carrier := {z | ∃ b : cycles J N, (boundaries J N).mkQ b = z ∧ Principal M (E.i ∘ b.val)}
  zero_mem' := ⟨0,map_zero _,0,by funext g; simp [delta]⟩
  add_mem' := by
    rintro _ _ ⟨b,rfl,y,hy⟩ ⟨c,rfl,z,hz⟩
    refine ⟨b+c,map_add _ _ _,y+z,?_⟩
    funext g
    change M g (y+z) - (y+z) = E.i (b.val g + c.val g)
    have e : M g y - y = E.i (b.val g) := congrFun hy g
    have d : M g z - z = E.i (c.val g) := congrFun hz g
    rw [map_add,map_add,← e,← d]
    abel
  neg_mem' := by
    rintro _ ⟨b,rfl,y,hy⟩
    refine ⟨-b,map_neg _ _, -y,?_⟩
    funext g
    change M g (-y) - -y = E.i (-b.val g)
    have e : M g y - y = E.i (b.val g) := congrFun hy g
    rw [map_neg,map_neg,← e]
    abel

theorem mem_kummer (b : cycles J N) :
    (boundaries J N).mkQ b ∈ kummer E N ↔ Principal M (E.i ∘ b.val) := by
  constructor
  · rintro ⟨c,hc,geom⟩
    exact E.congr b c hc.symm geom
  · exact fun h => ⟨b,rfl,h⟩

/-- The image of the ordinary positive cycles, allowing orbitwise continuity
on D, without requiring continuity of G → End(D) into a discrete set. -/
def ordinaryImage (J : G →* Module.End R D) (N : G → Filter G) (W : Submodule R D) :
    Submodule R (H1 J N) :=
  ((values1 W N).comap (cycles J N).subtype).map (boundaries J N).mkQ

theorem mem_ordinaryImage (act : GlobalTorsion.Orbits J N) (b : cycles J N) :
    (boundaries J N).mkQ b ∈ ordinaryImage J N W ↔
      ∃ y, ∀ g, b.val g - d0 J y g ∈ W := by
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨x,hx⟩ := (class_eq b a).mp e.symm
    refine ⟨x,fun g => ?_⟩
    rw [hx,Pi.sub_apply,sub_sub_cancel]
    exact (show a.val ∈ values1 W N from ha).2 g
  · rintro ⟨y,hy⟩
    let a : cycles J N := ⟨d0 J y,fun g => (act y g).mono fun _ e => by
      simp only [d0,e],d1_d0 J y⟩
    refine ⟨b-a,⟨(b-a).property.1,hy⟩,?_⟩
    apply Eq.symm
    apply (class_eq _ _).mpr
    exact ⟨y,by rw [Submodule.coe_sub,sub_sub_cancel]⟩

namespace Division
variable (F : Division π N E)

include F in
theorem orbits : GlobalTorsion.Orbits J N := by
  intro x g
  exact (F.orbit (E.i x) g).mono fun _ h => E.injective (by rw [E.act,E.act]; exact h)

include F in
/-- The geometric differences of a point give a continuous D-valued cocycle
as soon as they lie in D. -/
theorem geometric_cycle (a : A) (ha : ∀ g, ∃ x, E.i x = delta M a g) :
    ∃ b : cycles J N, E.i ∘ b.val = delta M a := by
  choose b hb using ha
  have lc : LC₁ N b := by
    intro g
    exact (F.orbit a g).mono fun _ h => E.injective (by rw [hb,hb,delta,delta]; exact congrArg (· - a) h)
  have closed : d1 J b = 0 := by
    funext g h
    apply E.injective
    simp only [d1,map_add,map_sub,E.act,hb,delta,map_mul,Pi.zero_apply,map_zero]
    change M g (M h a) - M g a - (M g (M h a) - a) + (M g a - a) = 0
    abel
  exact ⟨⟨b,lc,closed⟩,funext hb⟩

theorem saturated (divide : ∀ x : D, ∃ y, π • y = x) (a : A)
    (x : D) (ha : F.φ a = E.i x) : ∃ z, E.i z = a := by
  obtain ⟨y,rfl⟩ := divide x
  obtain ⟨w,hw⟩ := F.kernel (a - E.i y) (by rw [map_sub,F.scalar,ha,sub_self])
  exact ⟨w+y,by rw [map_add,hw,sub_add_cancel]⟩

include F in
/-- A geometric division of the primitive divides the class. -/
theorem kummer_divide (divide : ∀ x : D, ∃ y, π • y = x)
    (z : H1 J N) (hz : z ∈ kummer E N) :
    ∃ w ∈ kummer E N, π • w = z := by
  obtain ⟨b,rfl,a,ha⟩ := hz
  obtain ⟨y,rfl⟩ := F.onto a
  have eq (g : G) : F.φ (delta M y g) = E.i (b.val g) := by
    rw [delta,map_sub,F.commute]
    exact congrFun ha g
  obtain ⟨c,hc⟩ := F.geometric_cycle y
    (fun g => F.saturated divide _ (b.val g) (eq g))
  refine ⟨(boundaries J N).mkQ c,(mem_kummer c).mpr ⟨y,hc.symm⟩,?_⟩
  rw [← map_smul]
  apply congrArg (boundaries J N).mkQ
  apply Subtype.ext
  funext g
  apply E.injective
  change E.i (π • c.val g) = E.i (b.val g)
  rw [← F.scalar,show E.i (c.val g) = delta M y g from congrFun hc g,eq]

include F in
theorem primary_H1 (comp : Compact N) (z : H1 J N) : ∃ n : ℕ, π ^ n • z = 0 := by
  obtain ⟨b,rfl⟩ := (boundaries J N).mkQ_surjective z
  obtain ⟨n,hn⟩ := bounded comp F.primary b.property.1
  refine ⟨n,?_⟩
  rw [← map_smul,show π ^ n • b = 0 from Subtype.ext (funext hn),map_zero]

end Division

/-- A π-divisible additive subgroup containing the π-torsion of a primary
submodule containing it already exhausts that submodule. -/
theorem equality_of_socle {Y : Type*} [AddCommGroup Y] [Module R Y]
    (P : Submodule R Y) (K : AddSubgroup Y)
    (primary : ∀ z : Y, ∃ n : ℕ, π ^ n • z = 0)
    (div : ∀ z ∈ K, ∃ w ∈ K, π • w = z)
    (incl : K ≤ P.toAddSubgroup)
    (socle : ∀ z ∈ P, π • z = 0 → z ∈ K) : K = P.toAddSubgroup := by
  apply le_antisymm incl
  intro z hz
  obtain ⟨n,hn⟩ := primary z
  induction n generalizing z with
  | zero =>
    rw [pow_zero,one_smul] at hn
    rw [hn]
    exact K.zero_mem
  | succ n ih =>
    rw [pow_succ,mul_smul] at hn
    obtain ⟨w,hw,e⟩ := div _ (ih (P.smul_mem π hz) hn)
    have h := socle (z-w) (P.sub_mem hz (incl hw)) (by rw [smul_sub,e,sub_self])
    exact (sub_add_cancel z w) ▸ K.add_mem h hw

namespace Reduction
variable {B : Type*} [AddCommGroup B] {H : Subgroup G} [H.Normal]
  {F : Division π N E} (C : Reduction F H B W)

include C in
theorem le_ordinary (comp : Compact N) (divide : ∀ x : D, ∃ y, π • y = x) :
    kummer E N ≤ (ordinaryImage J N W).toAddSubgroup := by
  rintro z ⟨b,rfl,hb⟩
  exact (mem_ordinaryImage F.orbits b).mpr (C.inclusion divide comp b hb)

include C in
theorem equality (comp : Compact N) (divide : ∀ x : D, ∃ y, π • y = x)
    (socle : ∀ z ∈ ordinaryImage J N W, π • z = 0 → z ∈ kummer E N) :
    kummer E N = (ordinaryImage J N W).toAddSubgroup :=
  equality_of_socle _ _ (F.primary_H1 comp) (F.kummer_divide divide)
    (C.le_ordinary comp divide) socle

end Reduction
end Selmer.KummerPreimage.Wild

#print axioms Selmer.KummerPreimage.Wild.mem_kummer
#print axioms Selmer.KummerPreimage.Wild.mem_ordinaryImage
#print axioms Selmer.KummerPreimage.Wild.Division.geometric_cycle
#print axioms Selmer.KummerPreimage.Wild.Division.kummer_divide
#print axioms Selmer.KummerPreimage.Wild.Division.primary_H1
#print axioms Selmer.KummerPreimage.Wild.equality_of_socle
#print axioms Selmer.KummerPreimage.Wild.Reduction.le_ordinary
#print axioms Selmer.KummerPreimage.Wild.Reduction.equality
