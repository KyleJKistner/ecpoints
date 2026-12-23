import MRField.Release.QADualityCocycles
import MRField.Release.QADualityLocal

/-!
# From saturated image digits to the paired coordinates

Evaluating at n+l before applying the scaled projector gives the digit
at n itself on each saturated image. Hence the local tests also work
for normalized point representatives at their original precision.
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


private theorem right_chart :
    ∃ i : Coordinates P.second.operator I.operator,
      (F).two = i.reindex P.second.scale := by
  unfold frame MRScout.Lattice.Trace.summand Primary.frame
  exact ⟨_,rfl⟩

def chart : Coordinates P.second.operator I.operator :=
  (P.right_chart φ hc hd ctrl I hi).choose

local notation "C" => P.chart φ hc hd ctrl I hi

theorem right_map : (F).two = (C).reindex P.second.scale :=
  (P.right_chart φ hc hd ctrl I hi).choose_spec

theorem chart_back (z : P.second.e.range) :
    (F).two.back ((C).iso z) = z.val := by
  rw [P.right_map]
  change P.second.scale.back ((C).iso.symm ((C).iso z)) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

/- This formula works for either member of the pair. -/
omit [Algebra k ℂ] in
theorem recover (B : Piece A p a) (n : ℕ) (x : B.lattice) :
    B.proj.scale.out (QADuality.Trace.digitAt A x.val (n+B.l)) = B.component n x := by
  have e := B.proj.scale.turn (B.component (n+B.l) x)
  exact e.trans (B.component_pow n B.l x)

theorem left_recover (n : ℕ) (x : U) :
    (F).one.out (QADuality.Trace.digitAt A x.val (n+P.l)) = ι (P.direct.component n x) :=
  congrArg ι (recover P.direct n x)

theorem right_recover (n : ℕ) (y : W) :
    (F).two.out (QADuality.Trace.digitAt A y.val (n+P.l)) = (C).iso (P.opposite.component n y) := by
  rw [P.right_map]
  exact congrArg (C).iso (recover P.opposite n y)

theorem left_intrinsic {x : G → U} (hx : P.direct.FromPoints φ hc x) (n : ℕ) :
    (fun g => ((F).one.back (ι (P.direct.component n (x g)))).val) ∈ Change.allowed A φ hc := by
  simp only [← P.left_recover φ hc hd ctrl I hi n]
  exact P.left_allowed φ hc hd ctrl I hi (hx.selmer (n+P.l))

theorem right_intrinsic {y : G → W} (hy : P.opposite.FromPoints φ⁻¹ invφ y) (n : ℕ) :
    (fun g => ((F).two.back ((C).iso (P.opposite.component n (y g)))).val)
      ∈ Change.allowed A φ⁻¹ invφ := by
  simp only [← P.right_recover φ hc hd ctrl I hi n]
  exact P.right_allowed φ hc hd ctrl I hi (hy.selmer (n+P.l))

end Projection
end QADuality
#print axioms QADuality.Projection.chart_back
#print axioms QADuality.Projection.left_recover
#print axioms QADuality.Projection.right_recover
#print axioms QADuality.Projection.left_intrinsic
#print axioms QADuality.Projection.right_intrinsic
