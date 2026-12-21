import Selmer.GoodPlaceGlobal
import Selmer.TowerAtPlace

/-!
# Omitted-place models from a geometric division tower

Starting with the same tower as the specialized representation, division
on the primary module and the first geometric kernel are automatic.
The finite unramified subgroup is the image of the integral Kummer
subgroup. On actual integral cocycles the test is vanishing on inertia.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.GoodPlace
open KummerPreimage KummerControl Primitive Filter Bar FibreSubgroup AllPlaces
open KummerPreimage.Tower

variable {Γ G A Y R T : Type*} [Group Γ] [Group G] [AddCommGroup A] [AddCommGroup Y]
    [CommRing R] [AddCommGroup T] [Module R T] {π : R}
    {M : Γ →* AddMonoid.End A} {U : G →* AddMonoid.End Y}
    {L : Γ →* Module.End R T} {N : Γ → Filter Γ} {O : G → Filter G}
    {W : Tower π L N M} (c : W.Compatible)
    {j : G →* Γ} (v : W.Place j U O)

def division : Wild.Division π O (v.embedding c) where
  φ := v.φ
  onto := v.surj
  commute := v.commute
  orbit := v.orbit
  scalar a := (v.scalar a.val).trans (congrArg v.i (scalar_phi c a).symm)
  kernel a ha := by
    obtain ⟨t,ht⟩ := v.localTower.onto_torsion 1 a (by rw [pow_one]; exact ha)
    exact ⟨pointAt c 1 t,ht⟩
  primary := primary c

theorem divide (x : primaryGroup c) : ∃ y, π • y = x := by
  simpa only [pow_one] using primary_divide c 1 x

variable {B : Type*} [AddCommGroup B] {I : Subgroup G}
  (C : Reduction (division c v) I B)
  (gen : Generates O I C.frLift)

def model : Model ((primaryAction c).comp j) O I where
  A := Y
  M := U
  E := v.embedding c
  π := π
  F := division c v
  B := B
  C := C
  gen := gen
  divide := divide c

/-- Projection of an integral cocycle to the n-th geometric kernel
inside the primary group. -/
def project (j : G →* Γ) (n : ℕ) (z : Z π (L.comp j) O) :
    cycles ((primaryAction c).comp j) O where
  val := pointAt c n ∘ z.val
  property := by
    constructor
    · intro g
      apply (z.property.1 g n).mono
      rintro h ⟨t,ht⟩
      apply Subtype.ext
      change W.t n (z.val h) = W.t n (z.val g)
      rw [← sub_eq_zero,← map_sub,W.kernel]
      exact ⟨t,ht⟩
    · have h : d1 (L.comp j) z.val = 0 := z.property.2
      change d1 ((primaryAction c).comp j) (pointAt c n ∘ z.val) = 0
      funext a b
      apply Subtype.ext
      have e := congrArg (W.t n) (congrFun (congrFun h a) b)
      change M (j a) (W.t n (z.val b)) - W.t n (z.val (a*b)) + W.t n (z.val a) = 0
      simpa only [d1,MonoidHom.comp_apply,map_add,map_sub,W.act,Pi.zero_apply,map_zero] using e

include gen in
theorem integral (digits : Digits π) (z : Z π (L.comp j) O) :
    (KummerControl.B π (L.comp j) O).mkQ z ∈ v.localTower.integral digits (v.compatible c) ↔
      ∀ u ∈ I, z.val u = 0 := by
  rw [v.localTower.mem_integral]
  have test (n : ℕ) : Principal U (v.localTower.t n ∘ z.val) ↔
      ∀ u ∈ I, pointAt c n (z.val u) = 0 := by
    have e := (C.kummer_iff gen (divide c)) ((boundaries ((primaryAction c).comp j) O).mkQ (project c j n z))
    rw [Wild.mem_kummer,unramified_iff C.inertia] at e
    exact e
  constructor
  · intro h u hu
    exact W.separate _ (fun n => congrArg Subtype.val ((test n).mp (h n) u hu))
  · intro h n
    exact (test n).mpr fun u hu => by rw [h u hu,map_zero]

variable {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V] {m : ℕ}
  {L' : Γ →* Module.End S V} (Q : Level π m L L')

include gen in
theorem finite (x : H1 (L'.comp j) O) :
    x ∈ Wild.kummer (finiteEmbedding ((torsionSequence c Q).restrict j) (v.embedding c)) O ↔
      onSubgroup (L'.comp j) O I x = 0 :=
  C.finite_kummer _ gen (divide c) x

include gen in
theorem image (digits : Digits π) (x : H1 (L'.comp j) O) :
    (∃ a ∈ v.localTower.integral digits (v.compatible c),
      (Place.localLevel Q j).mapH O a = x) ↔ onSubgroup (L'.comp j) O I x = 0 := by
  let X := (torsionSequence c Q).restrict j
  have h := v.localTower.reduction_iff (Place.localLevel Q j) X (v.embedding c)
    (v.identify c Q) (v.localTower.mem_integral digits (v.compatible c))
    (model c v C gen).geometric x
  rw [h,(model c v C gen).mem,C.zero gen (divide c)]
  exact C.finite_zero X gen (divide c) x

end Selmer.GoodPlace
#print axioms Selmer.GoodPlace.division
#print axioms Selmer.GoodPlace.model
#print axioms Selmer.GoodPlace.integral
#print axioms Selmer.GoodPlace.finite
#print axioms Selmer.GoodPlace.image
