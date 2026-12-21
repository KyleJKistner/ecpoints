import Selmer.ContinuousFibreDiagram

/-!
# Continuous cocycle lifting for a divisible coefficient module

Let V be the kernel of multiplication by r on D. In the application r = π^a
and the scalar on V is reduced along f. An action on the infinite discrete
module D only needs continuous orbit maps, even if its image in End(D)
is infinite. All corrections to cocycles are actual principal cochains.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.GlobalTorsion
open Filter Primitive Bar ContinuousFibre

variable {R S V D G : Type*} [CommRing R] [CommRing S]
  [AddCommGroup V] [Module S V] [AddCommGroup D] [Module R D] [Group G]

/-- A short exact sequence V → D → D, with second arrow multiplication by r. -/
structure Sequence (f : R →+* S) (r : R) (L : G →* Module.End S V)
    (H : G →* Module.End R D) where
  i : V →+ D
  injective : Function.Injective i
  equivariant : ∀ g x, i (L g x) = H g (i x)
  scalar : ∀ a x, i (f a • x) = a • i x
  exactness : ∀ y, r • y = 0 ↔ ∃ x, i x = y
  divide : ∀ y : D, ∃ z, r • z = y

/-- Continuity for each point of a discrete representation. -/
def Orbits (H : G →* Module.End R D) (N : G → Filter G) : Prop :=
  ∀ y, LC₁ N (fun g => H g y)

namespace Sequence
variable {f : R →+* S} {r : R} {L : G →* Module.End S V}
  {H : G →* Module.End R D} {N : G → Filter G} (X : Sequence f r L H)

/-- Restriction of the short exact sequence to a decomposition group. -/
def restrict {J : Type*} [Group J] (j : J →* G) :
    Sequence f r (L.comp j) (H.comp j) where
  i := X.i
  injective := X.injective
  equivariant g := X.equivariant (j g)
  scalar := X.scalar
  exactness := X.exactness
  divide := X.divide

theorem killed (x : V) : r • X.i x = 0 := (X.exactness _).mpr ⟨x,rfl⟩

theorem map_d0 (x : V) : X.i ∘ d0 L x = d0 H (X.i x) := by
  funext g
  simp only [Function.comp_apply,d0,map_sub,X.equivariant]

theorem map_d1 (a : G → V) (g h : G) :
    X.i (d1 L a g h) = d1 H (X.i ∘ a) g h := by
  simp only [Function.comp_apply,d1,map_add,map_sub,X.equivariant]

theorem lc_iff (a : G → V) : LC₁ N (X.i ∘ a) ↔ LC₁ N a :=
  ⟨fun h g => (h g).mono fun _ e => X.injective e,
    fun h g => (h g).mono fun _ e => congrArg X.i e⟩

theorem closed_iff (a : G → V) : d1 H (X.i ∘ a) = 0 ↔ d1 L a = 0 := by
  constructor
  · intro h
    funext g j
    apply X.injective
    simp only [X.map_d1,h,Pi.zero_apply,map_zero]
  · intro h
    funext g j
    rw [← X.map_d1,h]
    simp only [Pi.zero_apply,map_zero]

/-- H⁰(D) = 0 forces every primitive of a pushed-forward cocycle to
come from V. This is the injectivity argument on global H¹. -/
theorem principal_iff (fixed : ∀ y, (∀ g, H g y = y) → y = 0) (a : G → V) :
    (∃ y, d0 H y = X.i ∘ a) ↔ ∃ x, d0 L x = a := by
  constructor
  · rintro ⟨y,hy⟩
    have h : r • y = 0 := by
      apply fixed
      intro g
      rw [map_smul,← sub_eq_zero,← smul_sub]
      change r • d0 H y g = 0
      rw [hy]
      exact X.killed _
    obtain ⟨x,rfl⟩ := (X.exactness y).mp h
    rw [← X.map_d0] at hy
    exact ⟨x,funext fun g => X.injective (congrFun hy g)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨X.i x,(X.map_d0 x).symm⟩

/-- Correct a representative b of a class killed by r. If r b = d y,
choose z with r z = y. Then b − d z has values in the image of V, and
injectivity reflects continuity and the cocycle identity. -/
theorem lift (act : Orbits H N) (b : G → D) (hb : LC₁ N b) (closed : d1 H b = 0)
    (torsion : ∃ y, d0 H y = r • b) :
    ∃ a : G → V, LC₁ N a ∧ d1 L a = 0 ∧ ∃ z, d0 H z = b - X.i ∘ a := by
  obtain ⟨y,hy⟩ := torsion
  obtain ⟨z,rfl⟩ := X.divide y
  have hk (g : G) : r • (b - d0 H z) g = 0 := by
    rw [Pi.sub_apply,smul_sub,sub_eq_zero]
    change (r • b) g = _
    rw [← hy]
    simp only [d0,map_smul,smul_sub]
  choose a ha using fun g => (X.exactness _).mp (hk g)
  have ea : X.i ∘ a = b - d0 H z := funext ha
  refine ⟨a,(X.lc_iff a).mp ?_,(X.closed_iff a).mp ?_,z,?_⟩
  · rw [ea]
    intro g
    exact ((hb g).and (act z g)).mono fun _ h => by
      simp only [Pi.sub_apply,d0,h.1,h.2]
  · rw [ea]
    have e : d1 H (b - d0 H z) = d1 H b - d1 H (d0 H z) := by
      funext g j
      simp only [d1,Pi.sub_apply,map_sub]
      abel
    rw [e,closed,d1_d0,sub_zero]
  · rw [ea,sub_sub_cancel]

end Sequence
end Selmer.GlobalTorsion

#print axioms Selmer.GlobalTorsion.Sequence.principal_iff
#print axioms Selmer.GlobalTorsion.Sequence.lift
