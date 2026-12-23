import MRField.Release.ScoutLatOrder
import Mathlib.GroupTheory.Torsion

/-!
# Work only on p-primary torsion

The scaled coefficient endomorphisms need not act on points of infinite
order. The cyclotomic identity and Galois actions restrict to torsion.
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
namespace Primary
variable (p : ℕ)
local notation "X" => AddCommGroup.primaryComponent M p
local notation "j" => AddSubgroup.subtype (AddCommGroup.primaryComponent M p)

def operator (D : AddMonoid.End M) : AddMonoid.End X :=
  (D.comp j).codRestrict X (fun x => by
    obtain ⟨k,hk⟩ := AddCommGroup.mem_primaryComponent.mp x.property
    exact AddCommGroup.mem_primaryComponent.mpr ⟨k,show p^k • D x.val = 0 by
      rw [← map_nsmul,hk,map_zero]⟩)

theorem unwrap (D : AddMonoid.End M) (x : X) : j (operator p D x) = D (j x) := rfl

theorem unwrap_pow (D : AddMonoid.End M) (r : ℕ) (x : X) :
    j ((operator p D ^ r) x) = (D^r) (j x) := powers _ (unwrap p D) r x

theorem killed {x : X} : ((operator p D)^r) x = 0 ↔ (D^r) (j x) = 0 := by
  rw [← unwrap_pow]
  exact ⟨fun h => by rw [h,map_zero],fun h => Subtype.ext h⟩

theorem restrict_poly {a : ℕ} (h : poly p a D = 0) : poly p a (operator p D) = 0 := by
  apply AddMonoidHom.ext
  intro x
  have e := poly_map p a j (unwrap p D) x
  rw [h] at e
  exact Subtype.ext e

def action (ρ : DiscreteAction G M) : DiscreteAction G X where
  act :=
    { toFun g := operator p (ρ.act g)
      map_one' := by
        apply AddMonoidHom.ext
        intro x
        apply Subtype.ext
        change ρ.act 1 x.val = x.val
        rw [map_one];rfl
      map_mul' g t := by
        apply AddMonoidHom.ext
        intro x
        apply Subtype.ext
        change ρ.act (g*t) x.val = _
        rw [map_mul];rfl }
  lc x := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (ρ.lc x.val) g] with t ht
    exact Subtype.ext ht

theorem stable (h : ρ.stable D) : (action p ρ).stable (operator p D) := by
  intro g
  apply AddMonoidHom.ext
  intro x
  exact Subtype.ext (DFunLike.congr_fun (h g).eq x.val)

theorem finite (h : Finite (level D r)) : Finite (level (operator p D) r) :=
  Finite.of_injective (level.map r j (unwrap p D))
    (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun z : level D r => z.val) e)))

end Primary
end MRScout.Lattice
#print axioms MRScout.Lattice.Primary.killed
#print axioms MRScout.Lattice.Primary.restrict_poly
#print axioms MRScout.Lattice.Primary.stable
#print axioms MRScout.Lattice.Primary.finite
