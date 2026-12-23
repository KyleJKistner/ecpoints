import MRField.Release.QADualityLocal
import MRField.Release.ScoutLatFinite

/-!
# Vanishing of the projected cup at all finite places

The ambient Selmer condition on both twists supplies every local lift.
The left loss is the one prescribed by the frame.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8500
namespace QADuality
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open MRField Orbit MRScout MRScout.Abelian MRScout.Lattice
open scoped Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] [Algebra K ℂ]
    [IsScalarTower k K ℂ] (A : SAV.AbVar k)
    {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
    (j : AlgebraicClosure K →ₐ[K] ℂ) {p a : ℕ} [hp : Fact p.Prime]
local notation "G" => SAV.GK K
local notation "V" => Change.fibre A p a K
local notation "X" => Tors A p a K
local notation "E" => param A p a K
local notation "R" => AddMonoid.End X
local notation "Q" => Fraction.RatRing p R
local notation "ι" => Fraction.lift p R
open MRScout.Tower MRScout.Reduction

open MRScout.Normal OAI.NumberTheory.Transcendence.Arith.CentralLift
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
variable [NumberField K]
namespace Projection
variable {A T j} {x : Fraction.RatRing p (AddMonoid.End (Tors A p a K))}
    (P : Projection A T j x) (φ : SAV.GK K →* Indices p a) (hc : IsLocallyConstant φ)
    {t d : ℕ} (hd : 0 < d) (ctrl : Bounds.Control A T d)
    (I : Index P.first.operator t) (hi : I.Invariant (P.action φ hc))
local notation "F" => P.frame φ hc hd ctrl I hi
local notation "bd" => Balanced.bound A T j φ hc hd ctrl
local notation "b" => Loss.cost p a d + (P.l + t) + P.l
local notation "op" => Reduction.parameter (Primary.Frame.pairing F) b
local notation "cover" => Primary.Frame.cover F bd
local notation "invφ" => Reflect.locally φ hc

variable {n r : ℕ}

variable {ℓ : ℕ} [Fact ℓ.Prime] (i : qbar →+* Qpbar ℓ)
local notation "H" => Pass.stable b (Primary.Frame.law F (Full.law A T j φ hc))

theorem trivialAt (z : Change.selmer A φ hc (r+b)) (w : Change.selmer A φ⁻¹ invφ r) :
    UnitLocal.trivialAt i (Across.archive (Digit.upper (r := r) (n := 0) cover H
      (P.leftLevel φ hc hd ctrl I hi (r := r) z) (P.rightLevel φ hc hd ctrl I hi w))) := by
  obtain ⟨s,t',ex,ey,tx,ty⟩ := P.local_inputs φ hc hd ctrl I hi z w
  exact MRScout.Lattice.Place.allowed A T j φ hc r hd ctrl F i _ _ s t' ex ey tx ty

end Projection
end QADuality
#print axioms QADuality.Projection.trivialAt
