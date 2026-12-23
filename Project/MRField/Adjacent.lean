import MRField.ProfileOptimum

/-!
# The map between adjacent quotients
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace MRField.Isogeny.Kernel
open MRField
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
  {ρ : DiscreteAction G M} {D : AddMonoid.End M} {l b : ℕ}
  (N : Kernel ρ D l) (H : N.Subspace) (U : Set G)

def project : N.Space →+ (N.extend H).Space :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _) (by
    intro x hx
    change N.q x ∈ H.H
    rw [show N.q x = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hx]
    exact H.H.zero_mem)

theorem project_q (x : M) : N.project H (N.q x) = (N.extend H).q x := rfl

theorem project_surj : Function.Surjective (N.project H) := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  exact ⟨N.q x,rfl⟩

theorem project_ker : (N.project H).ker = H.H := by
  ext y
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  exact QuotientAddGroup.eq_zero_iff (N := (N.extend H).C) x

theorem project_action (g : G) (x : N.Space) :
    (N.extend H).action.act g (N.project H x) = N.project H (N.action.act g x) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rfl

theorem project_param (x : N.Space) :
    (N.extend H).parameter (N.project H x) = N.project H (N.parameter x) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rfl

theorem project_iff (x : N.Space) :
    N.project H x ∈ level (N.extend H).parameter b ↔ (N.parameter^b) x ∈ H.H := by
  rw [level.mem,← LiftGap.powers (fun x => (N.project_param H x).symm),
    ← AddMonoidHom.mem_ker,N.project_ker]

def coboundary : N.Space →+ (U → N.Space) where
  toFun x t := N.action.boundary x t.val
  map_zero' := funext fun t => by simp [DiscreteAction.boundary]
  map_add' x y := by
    funext t
    simp only [Pi.add_apply,DiscreteAction.boundary,map_add]
    abel

def invariants (b : ℕ) := (N.coboundary U).ker ⊓ level N.parameter b

theorem invariant_card (b : ℕ) : Nat.card (N.invariants U b) = counts N b U := by
  let f : N.invariants U b → fixedBy N b U := fun x =>
    ⟨⟨_,x.prop.2⟩,fun g hg => sub_eq_zero.mp
      (congrFun (show N.coboundary U x.val = 0 from x.prop.1) ⟨g,hg⟩)⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · exact fun _ _ h => Subtype.ext (by have e := congrArg (fun x => x.val.val) h; exact e)
  rintro ⟨x,hx⟩
  exact ⟨⟨x.val,show N.coboundary U x.val = 0 from
    funext fun t => sub_eq_zero.mpr (hx t.val t.prop),x.prop⟩,rfl⟩

end MRField.Isogeny.Kernel
#print axioms MRField.Isogeny.Kernel.project_iff
#print axioms MRField.Isogeny.Kernel.invariant_card
