import MRField.Release.QACornerRetained
import MRField.Release.QACornerPairing
import MRField.Release.QACornerDecompose
import MRField.Release.ScoutDigitAction

/-! The old data and the secondary cochain on the actual finite levels.
The primitive is a function of the old scalar two-cochain, and is chosen
independently of the upper lifts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
namespace QACorner
open MRField MRField.Arch OAI.NumberTheory.Transcendence Arith

structure Support {K : Type} [Field K] [NumberField K]
    (S : Set (FinPlace (number K))) (p : ℕ) : Prop where
  odd : 2 < p
  away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p
  clears : ∃ s₀ : Set Nat.Primes, Idele.Clears (number K) s₀ ∧
    ∀ v ∉ S, FinPlace.resPrime v ∉ s₀

namespace Projection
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

abbrev Solution :=
  letI := AddCommGroup.zmodModule h
  letI := action (level.action 1 L)
  letI := action (level.action (1+n) L)
  X.levels.Solution

/-- Only the residual vector has to vanish at all prolongations.
Higher precision is needed at a single chosen prolongation. -/
abbrev oldQuiet : Prop :=
  letI := AddCommGroup.zmodModule h
  letI := action (level.action 1 L)
  letI := action (level.action (1+n) L)
  Quiet S X.levels.oldVector

theorem oldQuiet_of_silent (a : UnramifiedOld S F) : X.oldQuiet h S := by
  let := AddCommGroup.zmodModule h
  let := action (level.action 1 L)
  let := action (level.action (1+n) L)
  intro ℓ _ e v u hu
  exact quiet_old S X.levels a e v u hu

abbrev oldPlaces : Prop :=
  letI := AddCommGroup.zmodModule h
  letI := AddCommGroup.zmodModule (Residue.dual_exponent f h)
  letI := action (level.action 1 L)
  letI := action (level.action (1+n) L)
  letI := action (level.action 1 H)
  letI := action (level.action (1+n) H)
  X.levels.OldPlaces Y.levels B S

/-- The coefficient product in the old squarefree algebra. -/
abbrev oldPair (I : Finset ι) : G → G → ZMod p :=
  letI := AddCommGroup.zmodModule h
  letI := AddCommGroup.zmodModule (Residue.dual_exponent f h)
  letI := action (level.action 1 L)
  letI := action (level.action (1+n) L)
  letI := action (level.action 1 H)
  letI := action (level.action (1+n) H)
  X.levels.product Y.levels B I

/-- The single reading used for all marks. -/
abbrev oldPrimitive : G → ZMod p :=
  letI := Digit.scale χ
  canonical S (X.oldPair f h Y J)

/-- Mixed product before the correction. -/
abbrev mixed : G → G → ZMod p :=
  letI := AddCommGroup.zmodModule h
  letI := AddCommGroup.zmodModule (Residue.dual_exponent f h)
  letI := action (level.action 1 L)
  letI := action (level.action (1+n) L)
  letI := action (level.action 1 H)
  letI := action (level.action (1+n) H)
  X.levels.derivative Y.levels B

def correction (g u : G) : ZMod p :=
  X.mixed f h Y g u - F.digit s g z * (χ g * X.oldPrimitive f h Y S u)

/-- All place and regularity conditions concern the proper vertices.
There is no primitive, upper lift or differential in these inputs. -/
structure Source : Prop where
  support : Support S p
  paired : Paired f L H (1+n)
  opposite : ∀ g i, i ∈ J → F'.digit s g i = -F.digit s g i
  continuousX : F.continuous
  continuousY : F'.continuous
  switch : IsLocallyConstant (fun g => F.digit s g z)
  unramifiedX : X.oldQuiet h S
  unramifiedY : Y.oldQuiet (Residue.dual_exponent f h) S
  retained : X.oldPlaces f h Y S

theorem scalar_lc (a : ZMod p) :
    IsLocallyConstant (fun g : G => χ g * a) :=
  (((IsLocallyConstant.iff_eventually_eq _).mpr (lc_tateLine (number K) p)).comp_continuous
    (continuous_group K)).comp (· * a)

theorem source_old (d : X.Source f h Y S) (I : Finset ι) (hi : I ⊆ J) :
    letI := AddCommGroup.zmodModule h
    letI := AddCommGroup.zmodModule (Residue.dual_exponent f h)
    letI := action (level.action 1 L)
    letI := action (level.action (1+n) L)
    letI := action (level.action 1 H)
    letI := action (level.action (1+n) H)
    letI := Digit.scale χ
    X.levels.OldSolution Y.levels B S I := by
  let := AddCommGroup.zmodModule h
  let := AddCommGroup.zmodModule (Residue.dual_exponent f h)
  let := action (level.action 1 L)
  let := action (level.action (1+n) L)
  let := action (level.action 1 H)
  let := action (level.action (1+n) H)
  let := Digit.scale χ
  obtain ⟨s₀,clear,enlarge⟩ := d.support.clears
  let := X.levels.oldAction
  let := Y.levels.oldAction
  obtain ⟨ds,lc,o,q,eq⟩ := arithmetic_primitive S d.support.away
    (fun _ _ => rfl) (entry X.levels.box Y.levels.box B I) d.support.odd clear enlarge
    (X.levels.equivariant Y.levels B (residual_pairing f h L H d.paired) d.opposite I hi)
    (MRChecks.Expansion.crossed X.levels.box) (MRChecks.Expansion.crossed Y.levels.box)
    (X.levels.old_continuous d.continuousX) (Y.levels.old_continuous d.continuousY)
    d.unramifiedX d.unramifiedY (X.levels.retained Y.levels B S d.retained I hi)
  exact ⟨ds,lc,o,q,eq⟩

theorem primitive (d : X.Source f h Y S) :
    Descends S (X.oldPrimitive f h Y S) ∧ IsLocallyConstant (X.oldPrimitive f h Y S) ∧
    X.oldPrimitive f h Y S 1 = 0 ∧ Quiet S (X.oldPrimitive f h Y S) ∧
    ∀ g u, χ g * X.oldPrimitive f h Y S u - X.oldPrimitive f h Y S (g*u) +
      X.oldPrimitive f h Y S g = X.oldPair f h Y J g u := by
  let := AddCommGroup.zmodModule h
  let := AddCommGroup.zmodModule (Residue.dual_exponent f h)
  let := action (level.action 1 L)
  let := action (level.action (1+n) L)
  let := action (level.action 1 H)
  let := action (level.action (1+n) H)
  let := Digit.scale χ
  have hs := X.source_old f h Y S d J (Subset.refl J)
  exact ⟨hs.descent,hs.continuous,hs.one,hs.quiet,hs.solves⟩

end Projection
end QACorner
#print axioms QACorner.Projection.source_old
#print axioms QACorner.Projection.primitive
#print axioms QACorner.Projection.correction
#print axioms QACorner.Projection.oldQuiet_of_silent
