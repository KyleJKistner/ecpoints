import MRField.Release.QACornerPlaces
import MRField.Release.QACornerCalm
import MRField.Release.QACornerSites

/-! A single set of local hypotheses on the proper vertices supplies
the old descent, both lifting problems and every local comparison. -/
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

/-- Conditions at the retained places, the two test places and outside.
All submodules are chosen before entering the global lifting problem. -/
structure Region : Prop where
  out₀ : Point.place K a ∉ S
  out₁ : Point.place K b ∉ S
  zero : X.Distinguished f h Y a.2 (Pₓ a) (Pᵧ a)
  one : X.Distinguished f h Y b.2 (Pₓ b) (Pᵧ b)
  usual : ∀ v : S, X.Regular f h Y (pointAt v.val) (Pₓ (standard v.val)) (Pᵧ (standard v.val))
  outside : ∀ v ∉ S, v ≠ Point.place K a → v ≠ Point.place K b →
    Unused (pointAt v) F (Pₓ (standard v)) ∧ Unused (pointAt v) F' (Pᵧ (standard v)) ∧
      ∀ u : localGal 𝓚 (pointAt v), u.val ∈ inertia v.resPrime.val →
        F.digit s (localMap (k := K) (pointAt v) u) z = 0
  split : ∀ i ∈ points, Point.place K i ∉ S → Split i.2 F L ∧ Split i.2 F' H

theorem region_entry (d : X.Region f h Y S a b Pₓ Pᵧ) (i : ↥points) :
    Admissible F (Point.map K i.val) (Pₓ i.val) ∧
    Admissible F' (Point.map K i.val) (Pᵧ i.val) := by
  obtain ⟨i,hi⟩ := i
  rcases hi with rfl | rfl | ⟨v,hv,hw,rfl⟩
  · obtain ⟨l,r,_⟩ := X.distinguished_entry f h Y _ d.zero
    exact ⟨l,r⟩
  · obtain ⟨l,r,_⟩ := X.distinguished_entry f h Y _ d.one
    exact ⟨l,r⟩
  by_cases vs : v ∈ S
  · exact X.regular_entry f h Y _ (d.usual ⟨v,vs⟩)
  obtain ⟨l,r,_⟩ := d.outside v vs hv hw
  exact ⟨.inl l.fixed,.inl r.fixed⟩

theorem region_calm (d : X.Region f h Y S a b Pₓ Pᵧ)
    (i : Point) (hi : i ∈ points) (out : Point.place K i ∉ S) :
    Calm i.2 F L ∧ Calm i.2 F' H := by
  have c : SilentInertia i.2 F ∧ SilentInertia i.2 F' := by
    rcases hi with rfl | rfl | ⟨v,hv,hw,rfl⟩
    · exact (X.distinguished_entry f h Y _ d.zero).2.2
    · exact (X.distinguished_entry f h Y _ d.one).2.2
    rw [Point.standard_place] at out
    obtain ⟨l,r,_⟩ := d.outside v out hv hw
    exact ⟨unused_silent _ l,unused_silent _ r⟩
  exact ⟨calm _ (d.split i hi out).1 c.1,calm _ (d.split i hi out).2 c.2⟩

theorem region_source (d : X.Region f h Y S a b Pₓ Pᵧ) (support : Support S p)
    (paired : Paired f L H (1+height))
    (opp : ∀ g i, i ∈ J → F'.digit s g i = -F.digit s g i)
    (cx : F.continuous) (cy : F'.continuous)
    (switch : IsLocallyConstant (fun g => F.digit s g z)) : X.Source f h Y S := by
  refine ⟨support,paired,opp,cx,cy,switch,?_,?_,?_⟩
  · apply X.quiet_of_chosen
    intro v hv
    obtain ⟨i,hi,ev⟩ := Point.cover a b v
    exact ⟨i.1.val,inferInstance,i.2,ev,(X.region_calm f h Y S a b Pₓ Pᵧ d i hi
      (fun h => hv (ev ▸ h))).1⟩
  · apply Y.quiet_of_chosen
    intro v hv
    obtain ⟨i,hi,ev⟩ := Point.cover a b v
    exact ⟨i.1.val,inferInstance,i.2,ev,(X.region_calm f h Y S a b Pₓ Pᵧ d i hi
      (fun h => hv (ev ▸ h))).2⟩
  exact X.retained_of_regular f h Y S (fun v => ⟨_,_,d.usual v⟩)

end QACorner.Projection
#print axioms QACorner.Projection.region_entry
#print axioms QACorner.Projection.region_calm
#print axioms QACorner.Projection.region_source
