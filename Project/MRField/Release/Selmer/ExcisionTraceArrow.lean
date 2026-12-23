import MRField.Release.Selmer.Subcomplex

/-!
# Squares of global and local groups for (A.5)

Arrows point in the direction of cochain pullback. The maps of groups
and places thus run from the target diagram to the source diagram.
-/

set_option autoImplicit false
namespace Selmer.ExcisionTrace
open Boundary Filter

variable {Γ G S T : Type*} [Group Γ] [Group G]

structure Arrow (A : Sites Γ S) (B : Sites G T) where
  φ : G →* Γ
  j : T → S
  r : ∀ v, B.D v →* A.D (j v)
  square : ∀ v g, φ (B.loc v g) = A.loc (j v) (r v g)

namespace Arrow
variable {A : Sites Γ S} {B : Sites G T} (s : Arrow A B)

structure Continuous (N : Γ → Filter Γ) (O : ∀ v, A.D v → Filter (A.D v))
    (M : G → Filter G) (P : ∀ v, B.D v → Filter (B.D v)) : Prop where
  glob : ∀ g, Tendsto s.φ (M g) (N (s.φ g))
  loc : ∀ v g, Tendsto (s.r v) (P v g) (O (s.j v) (s.r v g))

def top (R : Type*) [CommRing R] : A.Top R →ₗ[R] B.Top R where
  toFun z := (fun g h i => z.1 (s.φ g) (s.φ h) (s.φ i),
    fun v g h => z.2 (s.j v) (s.r v g) (s.r v h))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Arrow
end Selmer.ExcisionTrace
