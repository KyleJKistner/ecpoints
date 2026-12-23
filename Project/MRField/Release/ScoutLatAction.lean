import MRField.Release.ScoutLatProject
import MRField.Release.ScoutAction
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Descend both locally constant actions

A stable kernel gives the quotient action. The return map is equivariant
if the composite on the original representation commutes with the action.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 5500
namespace MRScout.Lattice
open MRField MRScout.Tower Function
open scoped Classical
variable {M N Z W : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup W]
  {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End W} {l t c r : ℕ}
variable {G : Type} [Group G] [TopologicalSpace G]
  {ρ σ : DiscreteAction G M} {α β : DiscreteAction G N} {γ : DiscreteAction G W}
  {L : Scale D E l} {R : Scale D E t} {P : Family D Z} {s : G → Z → Z}

structure Carries (L : Scale D E l) (ρ : DiscreteAction G M) (α : DiscreteAction G N) : Prop where
  out (g : G) (x : M) : L.out (ρ.act g x) = α.act g (L.out x)
  back (g : G) (y : N) : L.back (α.act g y) = ρ.act g (L.back y)

namespace Scale
variable (f : Scale D E l) (a : DiscreteAction G M)

def Preserves : Prop := ∀ g, f.out.ker ≤ (f.out.comp (a.act g)).ker

def motion (h : f.Preserves a) (g : G) : AddMonoid.End N :=
  f.out.liftOfRightInverseAux (surjInv f.onto) (rightInverse_surjInv f.onto)
    (f.out.comp (a.act g)) (h g)

theorem motion_on (h : f.Preserves a) (g : G) (x : M) :
    f.motion a h g (f.out x) = f.out (a.act g x) :=
  AddMonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _

def action (h : f.Preserves a) : DiscreteAction G N where
  act := {
    toFun := f.motion a h
    map_one' := by
      apply AddMonoidHom.ext
      intro x
      obtain ⟨y,rfl⟩ := f.onto x
      change f.motion a h 1 (f.out y) = f.out y
      rw [f.motion_on,map_one]
      rfl
    map_mul' := by
      intro i j
      apply AddMonoidHom.ext
      intro x
      obtain ⟨y,rfl⟩ := f.onto x
      change f.motion a h (i*j) (f.out y) = f.motion a h i (f.motion a h j (f.out y))
      rw [f.motion_on,f.motion_on,f.motion_on,map_mul]
      rfl }
  lc x := by
    obtain ⟨y,rfl⟩ := f.onto x
    change IsLocallyConstant (fun g => f.motion a h g (f.out y))
    simp only [motion_on]
    exact (a.lc y).comp f.out

theorem carries (h : f.Preserves a)
    (e : ∀ g x, f.back (f.out (a.act g x)) = a.act g (f.back (f.out x))) :
    Carries f a (f.action a h) where
  out g x := (f.motion_on a h g x).symm
  back g y := by
    obtain ⟨x,rfl⟩ := f.onto y
    change f.back (f.motion a h g (f.out x)) = _
    rw [f.motion_on,e]

end Scale

namespace Carries
variable (a : Carries L ρ α)

include a
theorem stable (h : ρ.stable D) : α.stable E := by
  intro g
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := L.onto y
  change α.act g (E (L.out x)) = E (α.act g (L.out x))
  rw [← L.forward,← a.out,← a.out,← L.forward]
  exact congrArg L.out (DFunLike.congr_fun (h g).eq x)

theorem out_boundary (x : M) (g : G) : L.out (ρ.boundary x g) = α.boundary (L.out x) g := by
  rw [DiscreteAction.boundary,DiscreteAction.boundary,map_sub,a.out]

theorem back_boundary (x : N) (g : G) : L.back (α.boundary x g) = ρ.boundary (L.back x) g := by
  rw [DiscreteAction.boundary,DiscreteAction.boundary,map_sub,a.back]

theorem comp {i : ℕ} {U : Scale E F i} (u : Carries U α γ) : Carries (L.comp U) ρ γ where
  out g x := by
    change U.out (L.out (ρ.act g x)) = _
    rw [a.out,u.out]
    rfl
  back g y := by
    change L.back (U.back (γ.act g y)) = _
    rw [u.back,a.back]
    rfl

end Carries

theorem law (base : Pass.Law P ρ σ s) (a : Carries L ρ α) (b : Carries R σ β) :
    Pass.Law (pull P L R) α β s where
  left := a.stable base.left
  right := b.stable base.right
  zero := base.zero
  move r g x y hx hy := by
    change P.b r (L.back (α.act g x)) (R.back (β.act g y)) = _
    rw [a.back,b.back]
    exact base.move r g _ _ (L.upper hx) (R.upper hy)

end MRScout.Lattice
#print axioms MRScout.Lattice.Scale.carries
#print axioms MRScout.Lattice.Carries.comp
#print axioms MRScout.Lattice.law

