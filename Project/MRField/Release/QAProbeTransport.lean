import MRField.Release.QAProbeIntegralAction
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Descend an integral representation along a surjective additive map.
For the upper module the map is reduction by the entire precision ideal. -/
noncomputable section
set_option autoImplicit false
namespace QAProbe
open MRChecks.Power MRChecks.Action Finset

variable {G R U V : Type} [Group G] [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup V]

structure Transport (ρ : G →* Module.End R U) (q : U →+ V) : Prop where
  sur : Function.Surjective q
  stable : ∀ (g : G) (x y : U), q x = q y → q (ρ g x) = q (ρ g y)

namespace Transport
variable {ρ : G →* Module.End R U} {q : U →+ V} (D : Transport ρ q)

def down (g : G) (v : V) : V := q (ρ g (D.sur v).choose)

theorem down_apply (g : G) (u : U) : D.down g (q u) = q (ρ g u) :=
  D.stable _ _ _ (D.sur (q u)).choose_spec

@[instance_reducible] def action : DistribMulAction G V where
  smul := D.down
  one_smul := by
    intro x
    obtain ⟨u,rfl⟩ := D.sur x
    change D.down 1 (q u) = q u
    rw [D.down_apply,map_one,Module.End.one_apply]
  mul_smul := by
    intro g h x
    obtain ⟨u,rfl⟩ := D.sur x
    change D.down (g*h) (q u) = D.down g (D.down h (q u))
    rw [D.down_apply,D.down_apply,D.down_apply,map_mul,Module.End.mul_apply]
  smul_zero := by
    intro g
    change D.down g 0 = 0
    rw [← q.map_zero,D.down_apply,map_zero]
  smul_add := by
    intro g x y
    obtain ⟨u,rfl⟩ := D.sur x
    obtain ⟨v,rfl⟩ := D.sur y
    change D.down g (q u + q v) = D.down g (q u) + D.down g (q v)
    rw [← map_add,D.down_apply,D.down_apply,D.down_apply,map_add,map_add]

theorem apply (g : G) (u : U) :
    letI := D.action
    g • q u = q (ρ g u) := D.down_apply g u

end Transport

namespace GridAction
variable {ι : Type} [DecidableEq ι] {π : R} (D : GridAction G π ι U)

abbrev High (π : R) (n : ℕ) (U : Type) [AddCommGroup U] [Module R U] :=
  U ⧸ multiples π n U

abbrev hi (π : R) (n : ℕ) (U : Type) [AddCommGroup U] [Module R U] : U →+ High π n U :=
  (multiples π n U).mkQ.toAddMonoidHom

theorem hi_zero (π : R) (n : ℕ) (u : U) : hi π n U u = 0 ↔ u ∈ multiples π n U :=
  Submodule.Quotient.mk_eq_zero _

theorem upper (z : ι) (J : Finset ι) :
    Transport (D.twist (z::J.toList) (insert z J)) (hi π (#J+2) U) where
  sur := Submodule.mkQ_surjective _
  stable g x y h := by
    rw [← sub_eq_zero,← map_sub,hi_zero] at h
    rw [← sub_eq_zero,← map_sub,← map_sub,hi_zero]
    obtain ⟨u,hu⟩ := h
    exact ⟨_,by rw [hu,map_smul]⟩

theorem upper_action (z : ι) (J : Finset ι) (g : G) (u : U) :
    letI := (D.upper z J).action
    g • hi π (#J+2) U u =
      hi π (#J+2) U (factor π (D.a g) (insert z J) (z::J.toList) • D.base g u) :=
  (D.upper z J).apply g u

end GridAction
end QAProbe

#print axioms QAProbe.Transport.action
#print axioms QAProbe.GridAction.hi_zero
#print axioms QAProbe.GridAction.upper_action
