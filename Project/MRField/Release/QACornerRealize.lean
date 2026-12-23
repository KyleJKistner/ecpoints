import MRField.Release.QACornerInitial
import MRField.Release.QACornerEquations

/-!
# Obtain the common upper solution on the actual global group

The hypotheses involve comparison and local conditions on groups of
crossed homomorphisms. The formal evaluation, its correction and the
finite representatives at every place are outputs.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6800
namespace QACorner.Readings
open Finset MRField MRField.LiftGap MRChecks MRChecks.Power MRChecks.Cochains
open MRChecks.Interpolation MRScout.Scalar
variable {K : Type} [Field K] [NumberField K]
    {ι U M : Type} [DecidableEq ι]
    {p t : ℕ} [Fact p.Prime] [AddCommGroup U] [Module (Coeff.O p t) U]
    [AddCommGroup M] {D : AddMonoid.End M} {ρ : DiscreteAction (SAV.GK K) M}
    {z : ι} {J : Finset ι}
    {F : Facets (Coeff.pi p t) z J (SAV.GK K) U}
    (q : Readings (Coeff.pi p t) U D) (L : ρ.stable D)
    (e : q.Compatible F ρ) (h : ∀ x : level D 1, p • x = 0)
local notation "π" => Coeff.pi p t
local notation "height" => (1+(#J+1))
variable {Place : Type} {A : Place → Type} (τ : ∀ v, A v → SAV.GK K)
    (P : ∀ v, Submodule (Coeff.O p t) (A v → U))

omit [NumberField K] in
theorem realize (T : q.Space ρ τ P (#J) height)
    {Z : Type} [AddCommGroup Z] (d : AddMonoid.End Z) [Finite d.ker]
    {l b N : ℕ} (c : Compare d T.E l) (gap : Windows.free (lengths d) b N)
    (enough : l+height ≤ N) (lo : b+l+2 ≤ #J)
    (cont : F.continuous) (hs : ∀ v, Admissible F (τ v) (P v)) :
    ∃ x : (q.projection L e).Solution h, ∀ v, (q.projection L e).localLift (τ v) (P v) ((q.projection L e).rep h x) := by
  obtain ⟨u,hu,lu,cu⟩ := T.raise d c gap enough lo (by omega) (Levels.total F)
    (q.initial L e h cont) (q.enter τ P hs)
  let := AddCommGroup.zmodModule h
  let := action (level.action 1 L)
  let := action (level.action height L)
  have lc : IsLocallyConstant ((q.projection L e).up u) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hu.1 g] with a ea
    exact Subtype.ext ea
  have crossed : Crossed ((q.projection L e).up u) := fun g a => Subtype.ext (hu.2 g a)
  refine ⟨⟨u,lc,crossed,cu⟩,?_⟩
  exact q.match_local L e τ P lu cu

end QACorner.Readings
#print axioms QACorner.Readings.realize
