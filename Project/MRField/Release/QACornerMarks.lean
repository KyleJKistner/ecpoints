import MRField.Release.QACornerTest
import MRField.Release.QACornerOptions

/-!
# The two distinguished places from option membership

Only the ramified option needs a rotation. No graph, transversality,
or normalization of all the coefficients is supplied separately.
-/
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
open MRChecks.Power MRChecks.Interpolation

def Inertial {W : Type} [AddCommGroup W] [Module R W] (C : Submodule R (A → W)) :=
  ∀ x ∈ C, ∀ a : A, a.val ∈ inertia ℓ → x a = 0

def SilentInertia (F : Facets π z J G U) : Prop :=
  ∀ a : A, a.val ∈ inertia ℓ → F.OldSilent (τ a)

inductive Normal (P₀ P₁ : Submodule R (A → U)) (Q₀ Q₁ : Submodule R (A → U')) : Prop where
  | anchor (a : A) (ha : a.val ∈ inertia ℓ)
      (rx : Rotation π a P₀) (ry : Rotation π a Q₀)
      (px : Inertial e P₁) (py : Inertial e Q₁)
      (hx : F.OldSilent (τ a)) (hy : F'.OldSilent (τ a))
  | fresh (a : A) (ha : a.val ∈ inertia ℓ)
      (rx : Rotation π a P₁) (ry : Rotation π a Q₁)
      (px : Inertial e P₀) (py : Inertial e Q₀)
      (hx : eval π (F.raw (τ a)) {z} ∈ multiples π 2 U)
      (hy : eval π (F'.raw (τ a)) {z} ∈ multiples π 2 U')

theorem normalize (many : J.Nonempty)
    (dx : F.Options τ z P₀ P₁) (dy : F'.Options τ z Q₀ Q₁)
    (d : Normal (F := F) (F' := F') e P₀ P₁ Q₀ Q₁) :
    Chart π P₀ P₁ (F.atSite τ) z J ∧ Chart π Q₀ Q₁ (F'.atSite τ) z J ∧
    MRChecks.Sites.TestPrime π (F.atSite τ) (F'.atSite τ) z J ∧
    SilentInertia e F ∧ SilentInertia e F' := by
  cases d with
  | anchor a ha rx ry px py hx hy =>
    have cx := Facets.option_zero τ dx rfl F.out many rx (fun x h => px x h a ha)
    have cy := Facets.option_zero τ dy rfl F'.out many ry (fun y h => py y h a ha)
    exact ⟨cx,cy,anchor_prime τ cx cy rx ry hx hy,
      fun g _ => Facets.old_graph τ rx ⟨cx.lo,cx.low⟩ hx g,
      fun g _ => Facets.old_graph τ ry ⟨cy.lo,cy.low⟩ hy g⟩
  | fresh a ha rx ry px py hx hy =>
    have cx := Facets.option_one τ dx rfl F.out many rx (fun x h => px x h a ha)
    have cy := Facets.option_one τ dy rfl F'.out many ry (fun y h => py y h a ha)
    exact ⟨cx,cy,fresh_prime τ cx cy rx ry hx hy,
      fun g hg => Facets.old_off τ ⟨cx.lo,cx.low⟩ (fun x h => px x h g hg),
      fun g hg => Facets.old_off τ ⟨cy.lo,cy.low⟩ (fun y h => py y h g hg)⟩

def Distinguished (P₁ : Submodule R (A → U)) (Q₁ : Submodule R (A → U')) :=
  J.Nonempty ∧ F'.still s τ ∧ X.High f Y e P₁ Q₁ ∧
    ∃ P₀ Q₀, F.Options τ z P₀ P₁ ∧ F'.Options τ z Q₀ Q₁ ∧
      X.Low f h Y e P₀ Q₀ ∧ Normal (F := F) (F' := F') e P₀ P₁ Q₀ Q₁

theorem distinguished_entry (d : X.Distinguished f h Y e P₁ Q₁) :
    Admissible F τ P₁ ∧ Admissible F' τ Q₁ ∧ SilentInertia e F ∧ SilentInertia e F' := by
  obtain ⟨many,_,_,_,_,dx,dy,_,norm⟩ := d
  obtain ⟨cx,cy,_,a,b⟩ := normalize e many dx dy norm
  exact ⟨.inr ⟨z,J,_,rfl,cx⟩,.inr ⟨z,J,_,rfl,cy⟩,a,b⟩

theorem distinguished_test (d : X.Distinguished f h Y e P₁ Q₁)
    (lx : X.localLift τ P₁ (X.rep h x))
    (ly : Y.localLift τ Q₁ (Y.rep (Residue.dual_exponent f h) y)) :
    X.Test f h Y x y e := by
  obtain ⟨many,still,high,_,_,dx,dy,low,norm⟩ := d
  obtain ⟨cx,cy,t,_,_⟩ := normalize e many dx dy norm
  exact X.test f h Y x y e cx cy still t low high lx ly

end QACorner.Projection
#print axioms QACorner.Projection.normalize
#print axioms QACorner.Projection.distinguished_entry
#print axioms QACorner.Projection.distinguished_test
