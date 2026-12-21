import Selmer.KummerPreimageTower
import Selmer.KummerControl
import Selmer.GlobalTorsion

/-!
# The preimage of an infinite local Kummer condition

The integral and infinite local groups are described separately by
principality in the geometric point group. Passing from a finite cocycle
to a compatible system of geometric primitives proves the comparison
without a surjectivity assumption on cohomology.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage
open Filter Primitive Bar ContinuousFibre FibreSubgroup KummerControl

variable {G A D R : Type*} [Group G] [AddCommGroup A] [CommRing R]
  [AddCommGroup D] [Module R D] {N : G → Filter G}
  {M : G →* AddMonoid.End A} {J : G →* Module.End R D}

/-- Inclusion of the divisible torsion group into geometric points. -/
structure Embedding (J : G →* Module.End R D) (M : G →* AddMonoid.End A) where
  i : D →+ A
  injective : Function.Injective i
  act : ∀ g x, i (J g x) = M g (i x)

/-- The test for an infinite class is independent of its representative. -/
theorem Embedding.congr (E : Embedding J M) (u v : cycles J N)
    (h : (boundaries J N).mkQ u = (boundaries J N).mkQ v)
    (hv : Principal M (E.i ∘ v.val)) : Principal M (E.i ∘ u.val) := by
  obtain ⟨w,hw⟩ := (class_eq u v).mp h
  obtain ⟨a,ha⟩ := hv
  refine ⟨E.i w + a,?_⟩
  have e : u.val = d0 J w + v.val := by rw [hw,sub_add_cancel]
  rw [e]
  funext g
  have hg : M g a - a = E.i (v.val g) := congrFun ha g
  simp only [Function.comp_apply,Pi.add_apply,delta,d0,map_add,map_sub,E.act]
  rw [← hg]
  abel

variable {T S V : Type*} [AddCommGroup T] [Module R T]
  [CommRing S] [AddCommGroup V] [Module S V]
  {π : R} {L : G →* Module.End R T} {L' : G →* Module.End S V}
  {m : ℕ} {f : R →+* S}

namespace Tower

variable (W : Tower π L N M) (Q : Level π m L L')
  (X : GlobalTorsion.Sequence f (π ^ m) L' J) (E : Embedding J M)
  (identify : ∀ t, W.t m t = E.i (X.i (Q.p t)))

include identify in
/-- A primitive in geometric points yields a lift of the original finite
cochain itself, with every projection principal. -/
theorem lift_finite (c : G → V) (hc : Principal M (E.i ∘ X.i ∘ c)) :
    ∃ z : Z π L N, Q.p ∘ z.val = c ∧ ∀ n, Principal M (W.t n ∘ z.val) := by
  obtain ⟨y,hy⟩ := hc
  have kill (g : G) : (W.φ ^ m) (delta M y g) = 0 := by
    obtain ⟨t,ht⟩ := Q.onto (c g)
    rw [hy,Function.comp_apply,Function.comp_apply,← ht,← identify]
    exact W.killed m t
  obtain ⟨z,hz,pz⟩ := W.lift m y kill
  refine ⟨z,funext fun g => X.injective (E.injective ?_),pz⟩
  change E.i (X.i (Q.p (z.val g))) = _
  rw [← identify]
  exact congrFun (hz.trans hy) g

variable {P : Submodule R (H π L N)} {Pinf : Submodule R (H1 J N)}
  (integral : ∀ z : Z π L N, (B π L N).mkQ z ∈ P ↔ ∀ n, Principal M (W.t n ∘ z.val))
  (infinite : ∀ b : cycles J N, (boundaries J N).mkQ b ∈ Pinf ↔ Principal M (E.i ∘ b.val))

include identify integral infinite in
/-- A class at level m comes from the integral Kummer group exactly when
its image in the divisible module satisfies the infinite Kummer test. -/
theorem reduction_iff (x : H1 L' N) :
    (∃ z ∈ P, Q.mapH N z = x) ↔ X.mapH N x ∈ Pinf := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,rfl⟩ := (B π L N).mkQ_surjective z
    rw [Q.mapH_apply,X.mapH_mk,infinite]
    have h := (integral a).mp hz m
    have e : E.i ∘ (X.mapZ N (Q.mapZ N a)).val = W.t m ∘ a.val :=
      funext fun g => (identify (a.val g)).symm
    rw [e]
    exact h
  · obtain ⟨c,rfl⟩ := (boundaries L' N).mkQ_surjective x
    rw [X.mapH_mk,infinite]
    intro hc
    obtain ⟨z,hz,pz⟩ := W.lift_finite Q X E identify c.val hc
    refine ⟨(B π L N).mkQ z,(integral z).mpr pz,?_⟩
    rw [Q.mapH_apply]
    exact congrArg (boundaries L' N).mkQ (Subtype.ext hz)

variable {Y₀ Y₁ : Type*} [AddCommGroup Y₀] [Module R Y₀] [AddCommGroup Y₁] [Module R Y₁]
  {K : Lattice π L N} {F : Presentation P Y₀ Y₁}

include identify integral infinite in
/-- The local statement used in GlobalTorsion.Sequence.Preimage. -/
theorem preimage (U : F.Lift K) (x : H1 L' N) :
    x ∈ LinearMap.range (positiveMap (U.positive Q)) ↔ X.mapH N x ∈ Pinf :=
  (U.image Q x).trans (W.reduction_iff Q X E identify integral infinite x)

end Tower
end Selmer.KummerPreimage

#print axioms Selmer.KummerPreimage.Embedding.congr
#print axioms Selmer.KummerPreimage.Tower.lift_finite
#print axioms Selmer.KummerPreimage.Tower.reduction_iff
#print axioms Selmer.KummerPreimage.Tower.preimage
