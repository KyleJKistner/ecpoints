import MRField.Release.QADualityIntrinsic
import MRField.Release.QADualityPlaces

/-!
# Local orthogonality of normalized point representatives

Use the actual digits in the two images. The corrected pairing takes
the quotient of the right image. The left digit at precision r+b
supplies a lift of the required left digit at precision r.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7800
namespace QADuality
open MRField Orbit SAV QAInterp MRChecks.Power MRScout.Lattice
open scoped Classical
variable {k : Type} [Field k] (A : SAV.AbVar k) {p a : ℕ} [hp : Fact p.Prime]
local notation "G" => GK k
local notation "Y" => QAInterp.Trace A p a
local notation "V" => Change.fibre A p a k
local notation "X" => Tors A p a k
local notation "D" => Change.D A p a k
local notation "E" => param A p a k
local notation "R" => Coeff.O p a
local notation "ϖ" => Coeff.pi p a
local notation "ρ" => QAInterp.rep (pointAction A k) p a
local notation "γ" => untwisted (pointAction A k) p a
open AlgebraicGeometry OAI.NumberTheory.Transcendence MRScout.Abelian
variable {A} [Algebra k ℂ] {L : (group A).alg.X.Line}
    {T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L}
    {j : AlgebraicClosure k →ₐ[k] ℂ}
local notation "Q" => Fraction.RatRing p (AddMonoid.End (Tors A p a k))
open MRScout MRScout.Tower MRScout.Reduction
namespace Projection
variable {u : Fraction.RatRing p (AddMonoid.End (Tors A p a k))}
    (P : Projection A T j u) (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ)
    {t d : ℕ} (hd : 0 < d) (ctrl : Bounds.Control A T d)
    (I : Index P.first.operator t) (hi : I.Invariant (P.action φ hc))
local notation "F" => P.frame φ hc hd ctrl I hi
local notation "bd" => Balanced.bound A T j φ hc hd ctrl
local notation "b" => Loss.cost p a d + (P.l + t) + P.l
local notation "op" => Reduction.parameter (Primary.Frame.pairing F) b
local notation "cover" => Primary.Frame.cover F bd
local notation "invφ" => Reflect.locally φ hc
local notation "U" => P.direct.lattice
local notation "W" => P.opposite.lattice
local notation "ι" => I.proj
local notation "C" => P.chart φ hc hd ctrl I hi
local notation "H" => Pass.stable b (Primary.Frame.law F (Full.law A T j φ hc))
variable (r : ℕ)

def left_digit (x : U) : level I.operator r :=
  ⟨ι (P.direct.component r x),I.scale.lower (P.direct.toLevel r x).prop⟩

def right_digit (y : W) : level op r :=
  ⟨(cover).q ((C).iso (P.opposite.component r y)),by
    rw [level.mem,← Reduction.powers]
    exact (congrArg (cover).q ((C).unitScale.lower (P.opposite.toLevel r y).prop)).trans
      (map_zero _)⟩

theorem left_lift (x : U) :
    (I.operator^b) (ι (P.direct.component (r+b) x)) = (P.left_digit I r x).val := by
  exact (I.scale.out_pow b _).symm.trans (congrArg ι (P.direct.component_pow r b x))

open MRScout.Normal OAI.NumberTheory.Transcendence.Arith.CentralLift
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local

variable [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (i : qbar →+* Qpbar ℓ)

theorem points_trivialAt {x : G → U} {y : G → W}
    (hx : P.direct.FromPoints φ hc x) (hy : P.opposite.FromPoints φ⁻¹ invφ y) :
    UnitLocal.trivialAt i (Across.archive (Digit.upper (r := r) (n := 0) cover H
      (fun g => P.left_digit I r (x g)) (fun g => P.right_digit φ hc hd ctrl I hi r (y g)))) := by
  exact MRScout.Lattice.Place.allowed A T j φ hc r hd ctrl F i _ _
    (fun g => ι (P.direct.component (r+b) (x g)))
    (fun g => (C).iso (P.opposite.component r (y g)))
    (fun g => P.left_lift (d := d) I r (x g)) (fun _ => rfl)
    (P.left_intrinsic φ hc hd ctrl I hi hx (r+b)) (P.right_intrinsic φ hc hd ctrl I hi hy r)

end Projection
end QADuality
#print axioms QADuality.Projection.left_digit
#print axioms QADuality.Projection.right_digit
#print axioms QADuality.Projection.left_lift
#print axioms QADuality.Projection.points_trivialAt
