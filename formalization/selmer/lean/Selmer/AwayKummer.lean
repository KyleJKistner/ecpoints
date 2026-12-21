import Selmer.AwayDivision
import Selmer.TowerAtPlace
import Selmer.WildKummer

/-!
# Geometric Kummer vanishing away from p

A geometric primitive has rational image under some isogeny power.
Correct it by a rational point, leaving a primitive in the actual
primary subgroup. This argument applies with arbitrary reduction and
also to every switched action with the indicated point data.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage
open Primitive Bar ContinuousFibre FibreSubgroup KummerControl

variable {G R A D : Type*} [Group G] [CommRing R] [AddCommGroup A]
  [AddCommGroup D] [Module R D] {π : R} {M : G →* AddMonoid.End A}
  {J : G →* Module.End R D} {N : G → Filter G}

namespace Away

variable (E : Embedding J M) (φ : AddMonoid.End A)
  (comm : ∀ g a, φ (M g a) = M g (φ a))
  (scalar : ∀ x, E.i (π • x) = φ (E.i x))
  (primary : ∀ x : D, ∃ n : ℕ, π ^ n • x = 0)
  (kernels : ∀ n : ℕ, ∀ a, (φ ^ n) a = 0 → ∃ x, E.i x = a)
  (finite : ∀ a, (Set.range fun g => M g a).Finite)
  (deep : Deep (rational M) φ)

include comm in
theorem stable (a : A) (ha : a ∈ rational M) : φ a ∈ rational M :=
  fun g => by rw [← comm,ha g]

include comm in
theorem comm_pow (g : G) (a : A) (n : ℕ) :
    (φ ^ n) (M g a) = M g ((φ ^ n) a) := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ']; exact (congrArg φ ih).trans (comm _ _)

include comm scalar primary kernels finite deep

/-- A geometric primitive can be replaced by a torsion primitive.
No compactness of the acting group is needed. -/
theorem torsion_primitive (b : G → D) (h : Principal M (E.i ∘ b)) :
    ∃ x, d0 J x = b := by
  obtain ⟨a,ha⟩ := h
  have fin : (Set.range b).Finite := by
    apply Set.Finite.of_finite_image _ E.injective.injOn
    rw [← Set.range_comp,← ha]
    exact ((finite a).image (fun y => y-a)).subset (by rintro _ ⟨g,rfl⟩; exact ⟨_,⟨g,rfl⟩,rfl⟩)
  obtain ⟨n,hn⟩ := finite_exponent (fun n x => π ^ n • x = 0)
    (fun i j x hx => by dsimp only at hx ⊢; rw [pow_add,mul_smul,hx,smul_zero])
    _ fin (fun x _ => primary x)
  have sc (n : ℕ) (x : D) : E.i (π ^ n • x) = (φ ^ n) (E.i x) := by
    induction n with
    | zero => rw [pow_zero,one_smul,pow_zero]; rfl
    | succ n ih => rw [pow_succ',mul_smul,scalar,ih,pow_succ']; rfl
  have rat : (φ ^ n) a ∈ rational M := by
    intro g
    rw [← sub_eq_zero,← comm_pow φ comm,← map_sub]
    change (φ ^ n) (delta M a g) = 0
    rw [ha,Function.comp_apply,← sc,hn _ ⟨g,rfl⟩,map_zero]
  obtain ⟨y,m,hm⟩ := correct _ _ (stable φ comm) deep a n rat
  obtain ⟨x,hx⟩ := kernels m _ hm
  refine ⟨x,funext fun g => E.injective ?_⟩
  have e : M g a - a = E.i (b g) := congrFun ha g
  rw [d0,map_sub,E.act,hx,map_sub,y.property g,← e]
  abel

/-- The actual image defined by principality in geometric points vanishes. -/
theorem kummer_zero (N : G → Filter G) : Wild.kummer E N = ⊥ := by
  apply bot_unique
  rintro _ ⟨b,rfl,h⟩
  exact (class_zero b).mpr (torsion_primitive E φ comm scalar primary kernels finite deep b.val h)

end Away

namespace Tower
variable {T : Type*} [AddCommGroup T] [Module R T] {L : G →* Module.End R T}
  {W : Tower π L N M} {E : Embedding J M} (P : W.Points E)
  {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V]
  {L' : G →* Module.End S V} {m : ℕ} {f : R →+* S}
  (Q : Level π m L L') (X : GlobalTorsion.Sequence f (π ^ m) L' J)
  (identify : ∀ t, W.t m t = E.i (X.i (Q.p t))) (hm : 0 < m)

include identify hm in
theorem Points.infinite_zero (deep : Away.Deep (rational M) W.φ) : P.infinite = ⊥ := by
  have kernels (n : ℕ) (a : A) (ha : (W.φ ^ n) a = 0) : ∃ x, E.i x = a := by
    induction n generalizing a with
    | zero => rw [pow_zero] at ha; exact ⟨0,(map_zero E.i).trans ha.symm⟩
    | succ n ih =>
      rw [pow_succ] at ha
      obtain ⟨x,hx⟩ := ih (W.φ a) ha
      exact P.divide_point Q X identify hm a x hx.symm
  apply bot_unique
  rintro _ ⟨b,hb,rfl⟩
  exact (class_zero b).mpr
    (Away.torsion_primitive E W.φ W.commute P.scalar P.primary kernels P.finite deep b.val hb)

include identify hm in
/-- At a nonsilent place the finite Kummer group can still be nonzero.
It is precisely the kernel of the map to infinite cohomology. -/
theorem Points.finite_away (deep : Away.Deep (rational M) W.φ) (x : H1 L' N) :
    (∃ z ∈ P.subgroup, Q.mapH N z = x) ↔ X.mapH N x = 0 := by
  rw [← Submodule.mem_bot (R := R),← P.infinite_zero Q X identify hm deep]
  exact P.reduction Q X identify x

end Tower
end Selmer.KummerPreimage

#print axioms Selmer.KummerPreimage.Away.torsion_primitive
#print axioms Selmer.KummerPreimage.Away.kummer_zero
#print axioms Selmer.KummerPreimage.Tower.Points.infinite_zero
#print axioms Selmer.KummerPreimage.Tower.Points.finite_away
