import MRField.StableQuotient
import MRField.Transfer

/-!
# Comparing global and local coefficient groups after the same change
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace MRField
open scoped Classical

namespace Isogeny
variable {G M U : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup M] [AddCommGroup U] {ρ : DiscreteAction G M} {D : AddMonoid.End M}
  {l : ℕ}

namespace Kernel
variable (N : Kernel ρ D l)
    {H : Type} [Group H] [TopologicalSpace H] {σ : DiscreteAction H U}
    {E : AddMonoid.End U} (j : M →+ U)
    (ej : ∀ x, j (D x) = E (j x)) (f : H →* G)
    (eq : ∀ g x, j (ρ.act (f g) x) = σ.act g (j x))

def transport (ej : ∀ x, j (D x) = E (j x)) (f : H →* G)
    (eq : ∀ g x, j (ρ.act (f g) x) = σ.act g (j x)) : Kernel σ E l where
  C := N.C.map j
  killed := by
    rintro _ ⟨x,hx,rfl⟩
    rw [level.mem,← LiftGap.powers ej,(level.mem _ _).mp (N.killed hx),map_zero]
  step := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨D x,N.step hx,ej x⟩
  stable := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨ρ.act (f g) x,N.stable _ hx,eq g x⟩

def includeAt : N.Space →+ (N.transport j ej f eq).Space :=
  QuotientAddGroup.map _ _ j (fun x hx => ⟨x,hx,rfl⟩)

theorem pushed (x : M) :
    N.includeAt j ej f eq (N.q x) = (N.transport j ej f eq).q (j x) := rfl

theorem descends (x : N.Space) :
    N.includeAt j ej f eq (N.parameter x) =
      (N.transport j ej f eq).parameter (N.includeAt j ej f eq x) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective N.C x
  exact congrArg (N.transport j ej f eq).q (ej x)

theorem returned (x : N.Space) :
    (N.transport j ej f eq).returnMap (N.includeAt j ej f eq x) = j (N.returnMap x) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective N.C x
  exact (LiftGap.powers ej l x).symm

theorem local_act (g : H) (x : N.Space) :
    N.includeAt j ej f eq (N.action.act (f g) x) =
      (N.transport j ej f eq).action.act g (N.includeAt j ej f eq x) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective N.C x
  exact congrArg (N.transport j ej f eq).q (eq g x)

theorem local_injective (hj : Function.Injective j) :
    Function.Injective (N.includeAt j ej f eq) := by
  intro a b
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective N.C a
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective N.C b
  change (N.transport j ej f eq).q (j x) = (N.transport j ej f eq).q (j y) → _
  intro h
  rw [← sub_eq_zero,← map_sub] at h ⊢
  have hm : j x - j y ∈ N.C.map j :=
    (QuotientAddGroup.eq_zero_iff (j x - j y)).mp h
  apply (QuotientAddGroup.eq_zero_iff (x-y)).mpr
  obtain ⟨w,hw,he⟩ := hm
  rw [← map_sub] at he
  exact (hj he) ▸ hw

theorem boundary (x : M) (g : G) :
    N.action.boundary (N.q x) g = N.q (ρ.boundary x g) :=
  (map_sub N.q _ _).symm

theorem returned_boundary (hd : ρ.stable D) (x : N.Space) (g : G) :
    ρ.boundary (N.returnMap x) g = N.returnMap (N.action.boundary x g) := by
  rw [DiscreteAction.boundary,DiscreteAction.boundary,map_sub,N.backwards hd]

end Kernel
end Isogeny
end MRField
#print axioms MRField.Isogeny.Kernel.returned_boundary
