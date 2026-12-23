import MRField.Cohomology
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Moving the coefficient lattice by a finite subgroup

The subgroup is specified on the geometric points. Stability under
the Galois action and the parameter descends both to the quotient.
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

structure Kernel (ρ : DiscreteAction G M) (D : AddMonoid.End M) (l : ℕ) where
  C : AddSubgroup M
  killed : C ≤ level D l
  stable : ∀ g, C ≤ C.comap (ρ.act g)
  step : C ≤ C.comap D

namespace Kernel
variable (N : Kernel ρ D l)

abbrev Space := M ⧸ N.C
abbrev q := QuotientAddGroup.mk' N.C

def parameter : AddMonoid.End N.Space :=
  QuotientAddGroup.map _ _ D N.step

def action : DiscreteAction G N.Space where
  act := {
    toFun g := QuotientAddGroup.map _ _ (ρ.act g) (N.stable g)
    map_one' := by
      ext x
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective N.C x
      change N.q (ρ.act 1 x) = N.q x
      rw [map_one]; rfl
    map_mul' g h := by
      ext x
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective N.C x
      change N.q (ρ.act (g*h) x) = N.q (ρ.act g (ρ.act h x))
      rw [map_mul]; rfl }
  lc := by
    intro x
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective N.C x
    exact (ρ.lc x).comp N.q

def returnMap : N.Space →+ M :=
  QuotientAddGroup.lift _ (D ^ l) N.killed

theorem forward (x : M) : N.parameter (N.q x) = N.q (D x) := rfl

theorem act (g : G) (x : M) : N.action.act g (N.q x) = N.q (ρ.act g x) := rfl

theorem recover (x : M) : N.returnMap (N.q x) = (D ^ l) x := rfl

theorem return_step (x : N.Space) : N.returnMap (N.parameter x) = D (N.returnMap x) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective N.C x
  change (D ^ l) (D x) = D ((D ^ l) x)
  rw [← end_mul,← end_mul,← pow_succ,← pow_succ']

theorem backwards (hd : ρ.stable D) (g : G) (x : N.Space) :
    N.returnMap (N.action.act g x) = ρ.act g (N.returnMap x) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective N.C x
  exact DFunLike.congr_fun (hd.pow l g).symm.eq x

theorem equivariant (hd : ρ.stable D) : N.action.stable N.parameter := by
  intro g
  show N.action.act g * N.parameter = N.parameter * N.action.act g
  ext x
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective N.C x
  exact congrArg N.q (DFunLike.congr_fun (hd g).eq x)

end Kernel
end Isogeny
end MRField
#print axioms MRField.Isogeny.Kernel.equivariant
