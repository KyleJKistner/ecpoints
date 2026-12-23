import MRField.RestrictionDual
import MRField.Cohomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness

/-! # Realizing the scalar tests on a finite group of actual cocycles -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 470000
namespace MRField.Detection
open MRChecks MRChecks.ScalarRows Module
open scoped Classical
variable {G M D : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] [Group D]
    {p : ℕ} [hp : Fact p.Prime] {φ : G →* D}
    {ρ : DiscreteAction G M} {H : AddSubgroup M} {E : AddSubgroup (G → M)}

structure Actual (p : ℕ) (φ : G →* D) (ρ : DiscreteAction G M)
    (H : AddSubgroup M) (E : AddSubgroup (G → M)) : Prop where
  kill : ∀ x ∈ H, p • x = 0
  stable : ∀ g, ∀ x ∈ H, ρ.act g x ∈ H
  fixes : ∀ g ∈ φ.ker, ∀ x ∈ H, ρ.act g x = x
  crosses : E ≤ ρ.cycles
  values : ∀ z ∈ E, ∀ g, z g ∈ H

namespace Actual
variable (a : Actual p φ ρ H E)

abbrev vectorH : Module (ZMod p) H :=
  AddCommGroup.zmodModule (fun x => Subtype.ext (a.kill _ x.prop))

abbrev vectorE : Module (ZMod p) E :=
  AddCommGroup.zmodModule (fun x => Subtype.ext (funext fun g =>
    a.kill _ (a.values _ x.prop g)))

def representation (g : G) : H →+ H :=
  ((ρ.act g).comp H.subtype).codRestrict _ fun x => a.stable g _ x.prop

def eval (g : G) : E →+ H where
  toFun z := ⟨z.val g,a.values _ z.prop g⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def rows [he : _root_.Finite E] : Space p φ := by
  letI := a.vectorH
  letI := a.vectorE
  exact {
    H := H
    E := E
    av := inferInstanceAs (AddCommGroup H)
    ae := inferInstanceAs (AddCommGroup E)
    me := a.vectorE
    mv := a.vectorH
    fe := @Module.Finite.of_finite (ZMod p) E _ _ a.vectorE he
    ρ := fun g => (a.representation g).toZModLinearMap p
    prod := fun g t x => Subtype.ext
      (show ρ.act g (ρ.act t x.val) = ρ.act (g*t) x.val by rw [map_mul]; rfl)
    fixed := fun g hg x => Subtype.ext (a.fixes g hg _ x.prop)
    x := fun g => (a.eval g).toZModLinearMap p
    cocycle := fun g t z => Subtype.ext ((a.crosses z.prop).2 g t) }

theorem detected [Finite E] (x : a.rows.E) (h : ∀ g, a.rows.x g x = 0) : x = 0 := by
  exact Subtype.ext (funext fun g => congrArg H.subtype (h g))

end Actual

theorem finrank_log (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    finrank (ZMod p) V = Nat.log p (Nat.card V) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card (α := ZMod p),
    ZMod.card,Nat.log_pow hp.out.one_lt]

end MRField.Detection
#print axioms MRField.Detection.Actual.detected
