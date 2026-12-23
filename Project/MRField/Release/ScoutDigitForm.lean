import MRField.Release.ScoutTopPair
import MRField.Release.ScoutTateLine
import Mathlib.Algebra.Module.ZMod

/-!
# An integral scalar pairing gives the exact mod-p linear pairing

Only the left-hand exponent is required. Right separation and the
exponent on the right follow from the character map already constructed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace MRScout.Residue
open MRField MRScout.Tower MRScout.Reduction MRScout.Scalar
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {D : AddMonoid.End M} {F : AddMonoid.End N}
  {r c p : ℕ} [Fact p.Prime]
local notation "U" => (AlgebraicClosure K)ˣ
local notation "X" => level D r
local notation "Y" => level F r
variable {P : Family D (Additive (AlgebraicClosure K)ˣ)} (f : Cover P F c)
  (h : ∀ x : level D r, p • x = 0)

omit [NumberField K] [Fact p.Prime] in
include h in
theorem exponent (x : X) (y : Y) : (pair f r x y).toMul ^ p = 1 := by
  have e : p • pair f r x y = 0 := by
    change p • Descend.dual f r y x = 0
    rw [← map_nsmul,h,map_zero]
  exact congrArg Additive.toMul e

omit [NumberField K] [Fact p.Prime] in
include f h in
theorem dual_exponent (y : Y) : p • y = 0 := by
  apply Descend.injective f r
  rw [map_zero,map_nsmul]
  apply AddMonoidHom.ext
  intro x
  change p • Descend.dual f r y x = 0
  rw [← map_nsmul,h,map_zero]

def value (x : X) (y : Y) : ZMod p :=
  (Line.exists_root K p _ (exponent f h x y)).choose

theorem value_spec (x : X) (y : Y) :
    Line.root K p (value f h x y) = pair f r x y :=
  (Line.exists_root K p _ (exponent f h x y)).choose_spec

def add : X →+ Y →+ ZMod p :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (value f h x) (by
    intro y z
    apply Line.unique K p
    rw [map_add,value_spec,value_spec,value_spec,map_add])) (by
    intro x z
    apply AddMonoidHom.ext
    intro y
    change value f h (x+z) y = value f h x y + value f h z y
    apply Line.unique K p
    rw [map_add,value_spec,value_spec,value_spec,map_add,AddMonoidHom.add_apply])

theorem separates (y : Y) (hy : y ≠ 0) : ∃ x, value f h x y ≠ 0 := by
  by_contra! e
  apply hy
  apply Descend.injective f r
  rw [map_zero]
  apply AddMonoidHom.ext
  intro x
  change pair f r x y = 0
  rw [← value_spec f h,e,map_zero]

def linear [Module (ZMod p) (level D r)] [Module (ZMod p) (level F r)] :
    (level D r) →ₗ[ZMod p] (level F r) →ₗ[ZMod p] ZMod p :=
  AddMonoidHom.toZModLinearMap p
    ((AddMonoidHom.toZModLinearMapEquiv p).toAddMonoidHom.comp (add f h))

theorem last (n i j : ℕ) (e : i+j=n) (x : level D (r+n)) (y : level F (r+n)) :
    pair f (r+n) (Scalar.shift D _ i x) (Scalar.shift F _ j y) =
      Line.root K p (value f h (level.reduce D r n x) (level.reduce F r n y)) := by
  rw [value_spec,Scalar.last f r n i j e]

theorem top (n : ℕ) (x : X) (y : level F (r+n)) :
    pair f (r+n) (Scalar.inject D r n x) y =
      Line.root K p (value f h x (level.reduce F r n y)) := by
  rw [value_spec,Scalar.top]

end MRScout.Residue
#print axioms MRScout.Residue.separates
#print axioms MRScout.Residue.linear
#print axioms MRScout.Residue.last
