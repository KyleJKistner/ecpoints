import Selmer.ScalarTwists
import Selmer.FixedDiagram
/-!
# Controlling every switch from one local calculation

At a place where the directions are trivial, transport the original
integral or ordinary local calculation along the equality of actions.
At every other place use residual invariant vanishing. The enlarged
positive complex is built from the baseline, including in degree two.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing
open Boundary ContinuousFibre FibreSubgroup

section Transport
variable {D J R V Y : Type*} [Group D] [CommRing J] [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup Y] [Module J Y]
  {N : D → Filter D} {L L' : D →* Module.End R V} {H H' : D →* Module.End J Y}
  {f : J →+* R} {r : J} {m : ℕ}

def Rule (X : GlobalTorsion.Sequence f (r ^ m) L H) (C : Positive L N)
    (P : Submodule J (H1 H N)) : Prop :=
  KummerPreimage.Certified.{_,_,_,_,_,0,0,0,0} X C P ∨ KummerPreimage.Ordinary X C P

private def moveCondition (e : H = H') (P : Submodule J (H1 H N)) :
    Submodule J (H1 H' N) := e ▸ P

theorem Rule.move {X : GlobalTorsion.Sequence f (r ^ m) L H} {X' : GlobalTorsion.Sequence f (r ^ m) L' H'}
    {C : Positive L N} {C' : Positive L' N} {P : Submodule J (H1 H N)}
    (data : Rule X C P) (lf : L = L') (hi : H = H')
    (same : X.i = X'.i) (terms : HEq C C') :
    Rule X' C' (moveCondition hi P) := by
  subst L'
  subst H'
  have e := eq_of_heq terms
  subst C'
  have ex : X = X' := by
    cases X
    cases X'
    simp only at same
    subst_vars
    rfl
  subst X'
  exact data

end Transport

variable {R G Γ I S J Y W k : Type*} [CommRing R] [CommGroup G] [Group Γ]
  [Fintype I] [DecidableEq I] [CommRing J] [AddCommGroup Y] [Module J Y]
  [Field k] [AddCommGroup W] [Module k W]
  {a : Γ →* Matrix I I R} {ν : Γ →* G} {L₀ : Γ →* Module.End k W}
  {π : J} {m : ℕ} {fJ : J →+* R} {N : Γ → Filter Γ}
  {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}
  {Q : FixedDiagram A N O a ν} {D : Layers a ν L₀ N π m fJ Y}

structure Baseline (Q : FixedDiagram A N O a ν) (D : Layers a ν L₀ N π m fJ Y) where
  retained : ∀ v, (∀ g, ν (A.loc v g) = 1) →
    Submodule J (H1 (D.action.comp (A.loc v)) (O v))
  check : ∀ v h, Rule (D.seq.restrict (A.loc v)) (Q.base.pos v) (retained v h)
  silent : ∀ v, ¬ (∀ g, ν (A.loc v g) = 1) →
    ∀ w, (∀ g, L₀ (A.loc v g) w = w) → w = 0

namespace Baseline
variable (P : Baseline Q D) (ψ : G →* J)

open Classical in
def places (v : S) : Submodule J (H1 ((D.twisted ψ).comp (A.loc v)) (O v)) :=
  if h : ∀ g, ν (A.loc v g) = 1 then
    moveCondition (D.unchanged ψ (A.loc v) h) (P.retained v h)
  else ⊥

variable (χ : G →* R) (lift : ∀ s, fJ (ψ s) = χ s)
  (low : ∀ s, ∃ t, ψ s - 1 = t * π)

include low in
theorem control (v : S) :
    Rule ((D.sequence ψ χ lift).restrict (A.loc v)) ((Q.fibre χ).pos v) (P.places ψ v) := by
  by_cases h : ∀ g, ν (A.loc v g) = 1
  · rw [places,dif_pos h]
    exact (P.check v h).move (FixedDiagram.unchanged (a := a) χ v h)
      (D.unchanged ψ (A.loc v) h) rfl (Q.fixed χ v h)
  · rw [places,dif_neg h,Q.changed χ v h]
    exact Or.inl (Or.inr ⟨rfl,rfl,D.silent ψ (A.loc v) low (P.silent v h)⟩)

include P lift low in
def integral [Fintype G] [DecidableEq G] :
    Integral a ν χ Q.source L₀ π m fJ Y where
  fibre := Q.fibre χ
  matching := Q.matching χ
  action := D.twisted ψ
  seq := D.sequence ψ χ lift
  orbits := D.continuous ψ Q.switches
  primary := D.primary
  i := D.i
  inj := D.inj
  act := D.residual ψ low
  tors y := (D.tors y).mp
  places := P.places ψ
  geometric := P.control ψ χ lift low

end Baseline
end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.Rule.move
#print axioms Selmer.SwitchRing.Baseline.control
#print axioms Selmer.SwitchRing.Baseline.integral
