import MRField.Release.QACornerRealize
import MRField.Release.QACornerComparison

/-!
# The only data involving the missing vertex

The comparison is on allowed cochains, and the length exclusion is
on the original parameter. Neither upper cocycle is chosen here.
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
open MRField.LiftGap

structure Window where
  readings : Readings π U D
  action : readings.Compatible F α
  same : readings.projection L action = X
  space : readings.Space α
    (fun i : ↥points => (Point.map K i.val : Point.group K i.val → G))
    (fun i => Pₓ i.val) (#J) (1+height)
  W : Type
  [ab : AddCommGroup W]
  parameter : AddMonoid.End W
  [finite : Finite parameter.ker]
  cost : ℕ
  lower : ℕ
  upper : ℕ
  comparison : Compare parameter space.E cost
  gap : MRChecks.Windows.free (lengths parameter) lower upper
  enough : cost+(1+height) ≤ upper
  room : lower+cost+2 ≤ #J

theorem from_window (w : X.Window a b Pₓ) (cont : F.continuous)
    (ready : ∀ i : ↥points, Admissible F (Point.map K i.val) (Pₓ i.val)) :
    ∃ x : X.Solution h, X.Fits h a b Pₓ x := by
  obtain @⟨read,compat,rfl,space,W,ab,op,finite,cost,lo,up,cmp,gap,enough,room⟩ := w
  obtain ⟨x,lx⟩ := read.realize L compat h _ _ space op cmp gap enough room cont ready
  exact ⟨x,fun i hi => lx ⟨i,hi⟩⟩

theorem both (d : X.Region f h Y S a b Pₓ Pᵧ)
    (cx : F.continuous) (cy : F'.continuous)
    (wx : X.Window a b Pₓ) (wy : Y.Window a b Pᵧ) :
    ∃ (x : X.Solution h) (y : Y.Solution (Residue.dual_exponent f h)),
      X.Fits h a b Pₓ x ∧ Y.Fits (Residue.dual_exponent f h) a b Pᵧ y := by
  have ok := X.region_entry f h Y S a b Pₓ Pᵧ d
  obtain ⟨x,lx⟩ := X.from_window h a b Pₓ wx cx (fun i => (ok i).1)
  obtain ⟨y,ly⟩ := Y.from_window (Residue.dual_exponent f h) a b Pᵧ wy cy (fun i => (ok i).2)
  exact ⟨x,y,lx,ly⟩

end QACorner.Projection
#print axioms QACorner.Projection.from_window
#print axioms QACorner.Projection.both
