import MRField.Release.QACornerRegion
import MRField.Release.QACornerReference

/-! # Removing an extra pair from the old support

At a fixed but ramified option the upper cochains can have nonzero
inertia values. It is enough for their old residual coefficients
to vanish, at a single chosen prolongation per place.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 8500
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
local notation "height" => (#J+1)

open Arith.Local
variable {ℓ : ℕ} [Fact ℓ.Prime] (e : qbar →+* Qpbar ℓ)
local notation "𝓚" => number K
local notation "τ" => localMap (k := K) e

def UnramifiedTable : Prop :=
  ∀ a : localGal 𝓚 e, a.val ∈ inertia ℓ →
    ∀ I ⊆ J, X.table (τ a) I = 0

def Removable : Prop := Split e F L ∧ X.UnramifiedTable e

include h in
theorem removable_of_calm (d : Calm e F L) : X.Removable e := by
  let := AddCommGroup.zmodModule h
  let := action (level.action 1 L)
  let := action (level.action (1+height) L)
  refine ⟨fun a ha => (d a ha).2,?_⟩
  intro a ha I hi
  exact (X.levels.old_coeff (τ a) hi).symm.trans
    (by rw [X.levels.old_zero (d a ha).1,map_zero])

theorem quiet_of_table
    (choose : ∀ v ∉ S, ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (e : qbar →+* Qpbar ℓ),
      finPlace 𝓚 e = v ∧ X.Removable e) : X.oldQuiet h S := by
  let := AddCommGroup.zmodModule h
  let := action (level.action 1 L)
  let := action (level.action (1+height) L)
  let := X.levels.oldAction
  apply quiet_of_prolongation S (MRChecks.Expansion.crossed X.levels.box)
  intro v hv
  obtain ⟨r,hr,i,eq,split,zero⟩ := choose v hv
  refine ⟨r,hr,i,eq,?_⟩
  intro a ha
  obtain ⟨slope,fix⟩ := split a ha
  refine ⟨?_,X.levels.old_fixed_action slope fix⟩
  apply Poly.ext
  intro I hi
  rw [X.levels.old_coeff _ hi,map_zero]
  exact zero a ha I hi

end QACorner.Projection
#print axioms QACorner.Projection.removable_of_calm
#print axioms QACorner.Projection.quiet_of_table
