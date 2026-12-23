import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Locally constant actions on abelian groups

We keep cocycles as functions. The vanishing test at level n requires
the correcting coboundary to take its primitive in the same torsion group.
-/
noncomputable section
set_option autoImplicit false
namespace MRField


theorem end_mul {M : Type} [AddCommGroup M] (f g : AddMonoid.End M) (x : M) :
    (f * g) x = f (g x) := rfl

structure DiscreteAction (G M : Type) [Group G] [TopologicalSpace G] [AddCommGroup M] where
  act : G →* AddMonoid.End M
  lc : ∀ x, IsLocallyConstant (fun g => act g x)

namespace DiscreteAction
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] (ρ : DiscreteAction G M)

def fixed : AddSubgroup M where
  carrier := {x | ∀ g, ρ.act g x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun {_ _} hx hy g => (map_add _ _ _).trans (congrArg₂ (·+·) (hx g) (hy g))
  neg_mem' := fun {_} hx g => (map_neg _ _).trans (congrArg Neg.neg (hx g))

def stable (D : AddMonoid.End M) : Prop := ∀ g, Commute (ρ.act g) D

variable {ρ} {D : AddMonoid.End M}

theorem stable.pow (hd : ρ.stable D) (n : ℕ) : ρ.stable (D ^ n) :=
  fun g => (hd g).pow_right n

def restrict (hd : ρ.stable D) : AddMonoid.End ρ.fixed where
  toFun x := ⟨D x.val,fun g => by
    change (ρ.act g * D) x.val = _
    rw [(hd g).eq]
    exact congrArg D (x.property g)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

variable (ρ)

def boundary (x : M) (g : G) : M := ρ.act g x - x

def crossed (z : G → M) : Prop := IsLocallyConstant z ∧
  ∀ g t, z (g * t) = z g + ρ.act g (z t)

theorem boundary_crossed (x : M) : ρ.crossed (ρ.boundary x) := by
  refine ⟨(ρ.lc x).comp (· - x),fun g t => ?_⟩
  simp only [boundary,map_mul,end_mul,map_sub]
  abel

theorem fixed_iff (x : M) : x ∈ ρ.fixed ↔ ρ.boundary x = 0 :=
  ⟨fun h => funext fun g => sub_eq_zero.mpr (h g),
    fun h g => sub_eq_zero.mp (congrFun h g)⟩

theorem boundary_sub (x y : M) (g : G) :
    ρ.boundary (x-y) g = ρ.boundary x g - ρ.boundary y g := by
  rw [boundary,boundary,boundary,map_sub]
  abel

theorem boundary_nsmul (x : M) (n : ℕ) (g : G) :
    ρ.boundary (n • x) g = n • ρ.boundary x g := by
  rw [boundary,boundary,map_nsmul,smul_sub]

theorem boundary_map (hd : ρ.stable D) (x : M) (g : G) :
    ρ.boundary (D x) g = D (ρ.boundary x g) := by
  rw [boundary,boundary,map_sub]
  exact congrArg (· - D x) (DFunLike.congr_fun (hd g).eq x)

def trivial (D : AddMonoid.End M) (n : ℕ) (z : G → M) : Prop :=
  ∃ t : M, (D ^ n) t = 0 ∧ ρ.boundary t = z

end DiscreteAction
end MRField
