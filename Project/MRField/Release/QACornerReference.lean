import MRField.Release.QACornerArithmetic
import MRField.Release.QACornerSheet

/-!
# The primitive is determined by the old readings

Replace the action on the right by a difference of values of the
crossed homomorphism. This makes the primitive a canonical function
of the support and the two old tables even for different upper twists.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
namespace QACorner.Projection
open Finset
open MRField MRField.Arch MRScout MRScout.Tower MRScout.Reduction MRScout.Scalar
open OAI.NumberTheory.Transcendence Arith Arith.CentralLift ECPoints.Global MRChecks.Cochains
variable {K : Type} [Field K] [NumberField K]
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {D : AddMonoid.End M} {E : AddMonoid.End N}
  {c p : ℕ} [Fact p.Prime]
  {P : Family D (Additive (AlgebraicClosure K)ˣ)} (f : Cover P E c)
  (h : ∀ x : level D 1, p • x = 0)
  {α : DiscreteAction (SAV.GK K) M} {β : DiscreteAction (SAV.GK K) N}
  {L : α.stable D} {H : β.stable E}
local notation "G" => SAV.GK K
local notation "χ" => MonoidHom.comp (tateLine (number K) p) (MulEquiv.toMonoidHom (group K))
local notation "σ" => spin (F := K) (L := AlgebraicClosure K)
variable {ι U U' : Type} [DecidableEq ι] {t : ℕ} {z : ι} {J : Finset ι}
    [AddCommGroup U] [Module (Coeff.O p t) U]
    [AddCommGroup U'] [Module (Coeff.O p t) U']
    {F : Facets (Coeff.pi p t) z J (SAV.GK K) U}
    {F' : Facets (Coeff.pi p t) z J (SAV.GK K) U'}
    (X : Projection F L) (Y : Projection F' H)
    (S : Set (FinPlace (number K)))
local notation "π" => Coeff.pi p t
local notation "s" => residue p t
local notation "B" => Residue.add f h
local notation "n" => (#J+1)

def table (g : G) (I : Finset ι) := X.red (F.raw g I)

theorem old_pair_formula (I : Finset ι) (hi : I ⊆ J) (g u : G) :
    X.oldPair f h Y I g u = ∑ A ∈ I.powerset,
      B (X.table g A) (Y.table (g*u) (I \ A) - Y.table g (I \ A)) := by
  let := AddCommGroup.zmodModule h
  let := AddCommGroup.zmodModule (Residue.dual_exponent f h)
  let := action (level.action 1 L)
  let := action (level.action (1+n) L)
  let := action (level.action 1 H)
  let := action (level.action (1+n) H)
  let := X.levels.oldAction
  let := Y.levels.oldAction
  have c : Crossed Y.levels.oldVector := MRChecks.Expansion.crossed Y.levels.box
  have val : g • Y.levels.oldVector u = Y.levels.oldVector (g*u) - Y.levels.oldVector g := by
    rw [c,add_sub_cancel_left]
  change entry X.levels.box Y.levels.box B I (X.levels.oldVector g)
    (g • Y.levels.oldVector u) = _
  rw [val,entry_apply]
  apply Finset.sum_congr rfl
  intro A ha
  change B (Poly.read J A (X.levels.oldVector g))
    (Poly.read J (I \ A) (Y.levels.oldVector (g*u) - Y.levels.oldVector g)) = _
  have sub : I \ A ⊆ J := sdiff_subset.trans hi
  rw [map_sub,X.levels.old_coeff g ((mem_powerset.mp ha).trans hi),
    Y.levels.old_coeff _ sub,Y.levels.old_coeff _ sub]
  rfl

variable {α₀ : DiscreteAction (SAV.GK K) M} {β₀ : DiscreteAction (SAV.GK K) N}
    {L₀ : α₀.stable D} {H₀ : β₀.stable E}
    {F₀ : Facets (Coeff.pi p t) z J (SAV.GK K) U}
    {F₁ : Facets (Coeff.pi p t) z J (SAV.GK K) U'}
    (X₀ : Projection F₀ L₀) (Y₀ : Projection F₁ H₀)

def AgreeOld (X : Projection F L) (X₀ : Projection F₀ L₀) :=
  ∀ g I, I ⊆ J → X.table g I = X₀.table g I

theorem reference_pair (a : X.AgreeOld X₀) (b : Y.AgreeOld Y₀)
    (I : Finset ι) (hi : I ⊆ J) : X.oldPair f h Y I = X₀.oldPair f h Y₀ I := by
  funext g u
  rw [old_pair_formula _ _ _ _ I hi,old_pair_formula _ _ _ _ I hi]
  apply Finset.sum_congr rfl
  intro A ha
  have sub : I \ A ⊆ J := sdiff_subset.trans hi
  rw [a g A ((mem_powerset.mp ha).trans hi),b (g*u) _ sub,b g _ sub]

/-- No Source, favorable new vertex, or solvability hypothesis is needed
to choose the reading on the reference box. -/
theorem reference (a : X.AgreeOld X₀) (b : Y.AgreeOld Y₀) :
    X.oldPrimitive f h Y S = X₀.oldPrimitive f h Y₀ S := by
  let := Digit.scale χ
  exact congrArg (canonical S) (X.reference_pair f h Y X₀ Y₀ a b J (Subset.refl J))

omit [NumberField K] in
theorem agree_of_switch (same : ∀ v, X.red v = X₀.red v)
    (d : ∀ g I, I ⊆ J → ∃ v, F.raw g I - F₀.raw g I = π • v) :
    X.AgreeOld X₀ := by
  intro g I hi
  obtain ⟨v,e⟩ := d g I hi
  unfold table
  rw [← same,← sub_eq_zero,← map_sub,e,X.red_pi]

end QACorner.Projection
#print axioms QACorner.Projection.old_pair_formula
#print axioms QACorner.Projection.reference_pair
#print axioms QACorner.Projection.reference
#print axioms QACorner.Projection.agree_of_switch
