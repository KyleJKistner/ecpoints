import MRField.Release.QACornerConjugate
import MRField.Release.QACornerMarks
import MRField.Release.QACornerOff

/-! Omitted places. Only residual actions and the old face are
transported between prolongations. Away from the two marks,
vanishing of inertia on the finite conditions also treats the whole
corrected two-cochain. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000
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
variable (x : X.Solution h) (y : Y.Solution (Residue.dual_exponent f h))
local notation "δ" => X.delta (X.rep h x)
local notation "y₁" => Y.up (Y.rep (Residue.dual_exponent f h) y)
local notation "b₂" => X.correction f h Y S
local notation "Z" => Across.archive (Digit.corrected f H δ y₁ b₂)
open Arith.Local MRScout.UnitLocal
variable {ℓ : ℕ} [Fact ℓ.Prime] (e : qbar →+* Qpbar ℓ)
local notation "A" => localGal (number K) e
local notation "τ" => localMap (k := K) e
local notation "𝓚" => number K
local notation "R" => Coeff.O p t
variable {P₀ P₁ : Submodule (Coeff.O p t) (localGal (number K) e → U)}
    {Q₀ Q₁ : Submodule (Coeff.O p t) (localGal (number K) e → U')}
open MRChecks.Faces

def Calm (F : Facets π z J G U) (L : α.stable D) :=
  letI := action (level.action 1 L)
  Levels.Calm (F := F) («s» := s) (V := level D 1) e

def Split (F : Facets π z J G U) (L : α.stable D) :=
  ∀ a : A, a.val ∈ inertia ℓ →
    (∀ i ∈ J, F.digit s (τ a) i = 0) ∧
    ∀ u : level D 1, (level.action 1 L).act (τ a) u = u

theorem calm (split : Split e F L) (silent : SilentInertia e F) : Calm e F L :=
  fun a ha => ⟨silent a ha,split a ha⟩

theorem quiet_of_chosen
    (d : ∀ v ∉ S, ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (e : qbar →+* Qpbar ℓ),
      finPlace 𝓚 e = v ∧ Calm e F L) : X.oldQuiet h S := by
  let := AddCommGroup.zmodModule h
  let := action (level.action 1 L)
  let := action (level.action (1+height) L)
  intro ℓ _ e v u hu
  exact X.levels.quiet_selected S d e v u hu

structure Unused (F : Facets π z J G U) (P₁ : Submodule R (A → U)) : Prop where
  fixed : F.fixed τ P₁
  inertia : Inertial e P₁

theorem unused_silent (d : Unused e F P₁) : SilentInertia e F :=
  fun a ha => Facets.old_off τ (Facets.old_fixed τ d.fixed)
    (fun u hu => d.inertia u hu a ha)

theorem unused_off (out : finPlace 𝓚 e ∉ S)
    (dx : Unused e F P₁) (dy : Unused e F' Q₁)
    (slope : ∀ a : A, a.val ∈ inertia ℓ → F.digit s (τ a) z = 0)
    (lx : X.localLift τ P₁ (X.rep h x))
    (ly : Y.localLift τ Q₁ (Y.rep (Residue.dual_exponent f h) y)) :
    X.Off f h Y S x y e :=
  X.by_inertia f h Y S x y e out
    (fun a ha => Facets.silent_off τ dx.fixed (fun u hu => dx.inertia u hu a ha))
    slope dx.inertia dy.inertia lx ly

theorem off_zero (d : X.Source f h Y S) (off : X.Off f h Y S x y e) :
    AnyPlace.zeroAt (finPlace 𝓚 e) Z := by
  obtain ⟨lc,cy,k⟩ := X.corrected_cycle f h Y S x y d
  exact AnyPlace.on_place _ (ι := e) rfl
    (UnitLocal.of_unramified e Z lc cy k (X.unramified f h Y S x y e d off))

end QACorner.Projection
#print axioms QACorner.Projection.calm
#print axioms QACorner.Projection.quiet_of_chosen
#print axioms QACorner.Projection.unused_silent
#print axioms QACorner.Projection.unused_off
#print axioms QACorner.Projection.off_zero
