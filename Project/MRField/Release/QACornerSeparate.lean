import MRField.Release.QACornerTrim
import MRField.Release.QACornerComparison

/-!
# Distinct supports for the old primitive and the local comparisons

R may include the two choices of an additional switched direction.
The old support S can omit both. Vanishing at a place in R outside S
uses the full ordinary comparison there.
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
variable (a b : Point) (Pₓ : Point.Conditions K (Coeff.O p t) U)
    (Pᵧ : Point.Conditions K (Coeff.O p t) U')
local notation "𝓚" => number K
local notation "points" => Point.places K a b

variable (R : Set (FinPlace (number K)))

structure Shrink : Prop where
  sub : S ⊆ R
  remove : ∀ v ∈ R, v ∉ S → X.Removable (pointAt v) ∧ Y.Removable (pointAt v)

theorem source_on (d : X.Region f h Y R a b Pₓ Pᵧ) (omitPair : X.Shrink Y S R)
    (support : Support S p) (paired : Paired f L H (1+height))
    (opp : ∀ g i, i ∈ J → F'.digit s g i = -F.digit s g i)
    (cx : F.continuous) (cy : F'.continuous)
    (switch : IsLocallyConstant (fun g => F.digit s g z)) : X.Source f h Y S := by
  have choice : ∀ v ∉ S, ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (e : qbar →+* Qpbar ℓ),
      finPlace 𝓚 e = v ∧ X.Removable e ∧ Y.Removable e := by
    intro v hv
    by_cases inR : v ∈ R
    · exact ⟨v.resPrime.val,inferInstance,pointAt v,finPlace_pointAt v,omitPair.remove v inR hv⟩
    obtain ⟨i,hi,ev⟩ := Point.cover a b v
    obtain ⟨l,r⟩ := X.region_calm f h Y R a b Pₓ Pᵧ d i hi (fun h => inR (ev ▸ h))
    exact ⟨i.1.val,inferInstance,i.2,ev,X.removable_of_calm h _ l,
      Y.removable_of_calm (Residue.dual_exponent f h) _ r⟩
  refine ⟨support,paired,opp,cx,cy,switch,?_,?_,?_⟩
  · apply X.quiet_of_table
    intro v hv
    obtain ⟨ℓ,hℓ,e,eq,l,_⟩ := choice v hv
    exact ⟨ℓ,hℓ,e,eq,l⟩
  · apply Y.quiet_of_table
    intro v hv
    obtain ⟨ℓ,hℓ,e,eq,_,r⟩ := choice v hv
    exact ⟨ℓ,hℓ,e,eq,r⟩
  exact X.retained_of_regular f h Y S (fun v => ⟨_,_,d.usual ⟨v.val,omitPair.sub v.property⟩⟩)

theorem comparisons_on (d : X.Region f h Y R a b Pₓ Pᵧ) (sub : S ⊆ R)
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
  by_cases old : v ∈ R
  · simpa only [finPlace_pointAt] using
      X.regular_zero f h Y S x y (pointAt v) (d.usual ⟨v,old⟩) left right
  obtain ⟨dx,dy,sl⟩ := d.outside v old va vb
  have off := X.unused_off f h Y S x y (pointAt v) (by rw [finPlace_pointAt]; exact fun h => old (sub h))
    dx dy sl left right
  simpa only [finPlace_pointAt] using X.off_zero f h Y S x y (pointAt v) src off

end QACorner.Projection
#print axioms QACorner.Projection.source_on
#print axioms QACorner.Projection.comparisons_on
