import Selmer.GoodPlaceReduction
import Selmer.AllPlaces

/-!
# Kummer images at a good unramified place

Frobenius and inertia determine a continuous cocycle. This identifies
the geometric Kummer image with the unramified subgroup for both the
divisible representation and any of its finite kernels. At infinite
level both groups are zero.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.GoodPlace
open KummerPreimage Filter Primitive Bar FibreSubgroup AllPlaces

variable {G A B R D : Type*} [Group G] [AddCommGroup A] [AddCommGroup B]
    [CommRing R] [AddCommGroup D] [Module R D]
    {N : G → Filter G} {J : G →* Module.End R D} {M : G →* AddMonoid.End A}
    {E : Embedding J M} {π : R} {I : Subgroup G}

/-- Frobenius powers are dense modulo inertia. -/
def Generates (N : G → Filter G) (I : Subgroup G) (s : G) : Prop :=
  ∀ a, ∀ U ∈ N a, ∃ n : ℕ, ∃ u ∈ I, s^n * u ∈ U

theorem zero_by_density {s : G} (gen : Generates N I s) (z : cycles J N)
    (zero : ∀ u ∈ I, z.val u = 0) (frob : z.val s = 0) : z.val = 0 := by
  have step (g : G) (h : z.val g = 0) : z.val (s*g) = 0 := by
    have e : J s (z.val g) - z.val (s*g) + z.val s = 0 :=
      congrFun (congrFun (show d1 J z.val = 0 from z.property.2) s) g
    simpa only [h,map_zero,zero_sub,frob,add_zero,neg_eq_zero] using e
  have all (n : ℕ) (u : G) (hu : u ∈ I) : z.val (s^n*u) = 0 := by
    induction n with
    | zero => rw [pow_zero,one_mul,zero _ hu]
    | succ n ih => rw [pow_succ',mul_assoc]; exact step _ ih
  funext g
  have lc : LC₁ N z.val := z.property.1
  obtain ⟨n,u,hu,h⟩ := gen g _ (lc g)
  exact (show z.val (s^n*u) = z.val g from h).symm.trans (all n u hu)

theorem unramified_iff (inert : ∀ u ∈ I, ∀ x, J u x = x)
    (z : cycles J N) :
    onSubgroup J N I ((boundaries J N).mkQ z) = 0 ↔ ∀ u ∈ I, z.val u = 0 := by
  unfold onSubgroup
  rw [pullH_mk,class_zero]
  constructor
  · rintro ⟨w,e⟩ a ha
    have h : J a w - w = z.val a := congrFun e (⟨a,ha⟩ : I)
    rw [inert a ha,sub_self] at h
    exact h.symm
  · intro h
    refine ⟨0,funext fun a => ?_⟩
    change J a.val 0 - 0 = z.val a.val
    rw [map_zero,sub_zero,h a.val a.property]

/-- The inertia kernel on the infinite representation is trivial under
the surjectivity test for the Frobenius difference. -/
theorem unramified_zero {s : G} (gen : Generates N I s)
    (inert : ∀ u ∈ I, ∀ x, J u x = x) (act : GlobalTorsion.Orbits J N)
    (onto : ∀ x, ∃ y, J s y - y = x) (x : H1 J N) :
    onSubgroup J N I x = 0 ↔ x = 0 := by
  constructor
  · obtain ⟨z,rfl⟩ := (boundaries J N).mkQ_surjective x
    rw [unramified_iff inert,class_zero]
    intro hx
    obtain ⟨w,hw⟩ := onto (z.val s)
    let a : cycles J N :=
      ⟨d0 J w,fun g => (act w g).mono fun _ e => congrArg (· - w) e,d1_d0 J w⟩
    have e : (z-a).val = 0 := zero_by_density gen _ (by
      intro u hu
      change z.val u - (J u w - w) = 0
      rw [hx u hu,inert u hu,sub_self,sub_self]) (by
      change z.val s - (J s w - w) = 0
      rw [hw,sub_self])
    exact ⟨w,(sub_eq_zero.mp e).symm⟩
  · rintro rfl
    exact map_zero _

variable {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V]
    {f : R →+* S} {r : R} {L : G →* Module.End S V} (X : GlobalTorsion.Sequence f r L J)

def finiteEmbedding (X : GlobalTorsion.Sequence f r L J) (E : Embedding J M) :
    Embedding L M where
  i := E.i.comp X.i
  injective := E.injective.comp X.injective
  act g x := by simp only [AddMonoidHom.comp_apply,X.equivariant,E.act]

theorem finite_iff (x : H1 L N) :
    x ∈ Wild.kummer (finiteEmbedding X E) N ↔ X.mapH N x ∈ Wild.kummer E N := by
  obtain ⟨c,rfl⟩ := (boundaries L N).mkQ_surjective x
  rw [X.mapH_mk,Wild.mem_kummer,Wild.mem_kummer]
  rfl

namespace Reduction
variable {F : Wild.Division π N E} (C : Reduction F I B)
    (gen : Generates N I C.frLift) (divide : ∀ x : D, ∃ y, π • y = x)

include gen divide

theorem zero (x : H1 J N) : onSubgroup J N I x = 0 ↔ x = 0 :=
  unramified_zero gen C.inertia F.orbits (C.lang_torsion divide) x

theorem kummer_iff (x : H1 J N) : x ∈ Wild.kummer E N ↔ onSubgroup J N I x = 0 := by
  constructor
  · obtain ⟨c,rfl⟩ := (boundaries J N).mkQ_surjective x
    rw [Wild.mem_kummer,unramified_iff C.inertia]
    exact C.geometric_unramified
  · rw [C.zero gen divide]
    rintro rfl
    exact AddSubgroup.zero_mem _

theorem kummer_zero : Wild.kummer E N = ⊥ := by
  ext x
  rw [C.kummer_iff gen divide,C.zero gen divide,AddSubgroup.mem_bot]

theorem finite_zero (x : H1 L N) : X.mapH N x = 0 ↔ onSubgroup L N I x = 0 := by
  rw [← C.zero gen divide]
  obtain ⟨z,rfl⟩ := (boundaries L N).mkQ_surjective x
  have inert (u : G) (hu : u ∈ I) (v : V) : L u v = v := by
    apply X.injective
    rw [X.equivariant,C.inertia u hu]
  rw [X.mapH_mk,unramified_iff C.inertia,unramified_iff inert]
  exact forall_congr' fun u => forall_congr' fun _ =>
    show X.i (z.val u) = 0 ↔ z.val u = 0 from map_eq_zero_iff _ X.injective

theorem finite_kummer (x : H1 L N) :
    x ∈ Wild.kummer (finiteEmbedding X E) N ↔ onSubgroup L N I x = 0 := by
  rw [finite_iff,C.kummer_zero gen divide,AddSubgroup.mem_bot,C.finite_zero X gen divide]

end Reduction
end Selmer.GoodPlace

#print axioms Selmer.GoodPlace.zero_by_density
#print axioms Selmer.GoodPlace.unramified_zero
#print axioms Selmer.GoodPlace.Reduction.kummer_iff
#print axioms Selmer.GoodPlace.Reduction.kummer_zero
#print axioms Selmer.GoodPlace.Reduction.finite_zero
#print axioms Selmer.GoodPlace.Reduction.finite_kummer
