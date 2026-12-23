import MRField.Release.QACornerRegion

/-! From one pair of global solutions and the original vertex tests
to the complete local comparison. -/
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
variable (a b : Point) (Pₓ : Point.Conditions K (Coeff.O p t) U)
    (Pᵧ : Point.Conditions K (Coeff.O p t) U')
local notation "𝓚" => number K
local notation "points" => Point.places K a b

def Fits (x : X.Solution h) :=
  ∀ i ∈ points, X.localLift (Point.map K i) (Pₓ i) (X.rep h x)

theorem region_comparisons (d : X.Region f h Y S a b Pₓ Pᵧ)
    (src : X.Source f h Y S)
    (lx : X.Fits h a b Pₓ x)
    (ly : Y.Fits (Residue.dual_exponent f h) a b Pᵧ y) :
    X.Test f h Y x y a.2 ∧ X.Test f h Y x y b.2 ∧
      ∀ v, v ≠ Point.place K a → v ≠ Point.place K b →
        AnyPlace.zeroAt v Z := by
  have ha : a ∈ points := .inl rfl
  have hb : b ∈ points := .inr (.inl rfl)
  refine ⟨X.distinguished_test f h Y x y _ d.zero (lx a ha) (ly a ha),
    X.distinguished_test f h Y x y _ d.one (lx b hb) (ly b hb),?_⟩
  intro v va vb
  have hv : standard v ∈ points := .inr (.inr ⟨v,va,vb,rfl⟩)
  have left := lx _ hv
  have right := ly _ hv
  by_cases old : v ∈ S
  · simpa only [finPlace_pointAt] using
      X.regular_zero f h Y S x y (pointAt v) (d.usual ⟨v,old⟩) left right
  obtain ⟨dx,dy,sl⟩ := d.outside v old va vb
  have off := X.unused_off f h Y S x y (pointAt v) (by rwa [finPlace_pointAt])
    dx dy sl left right
  simpa only [finPlace_pointAt] using X.off_zero f h Y S x y (pointAt v) src off

end QACorner.Projection
#print axioms QACorner.Projection.region_comparisons
