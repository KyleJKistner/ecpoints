import MRField.Release.QACornerEffective
import MRField.Release.QACornerCups
import MRField.Release.QADualityProjection

/-! On the arithmetic frame from §2, both local returns hold
at every character and every point, including the index on side one. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9400
namespace QACorner.Lattice
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open MRField Orbit MRScout MRScout.Abelian MRScout.Lattice
open scoped Classical QADuality
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (A : SAV.AbVar K)
    {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap K ℂ)) L)
    (j : AlgebraicClosure K →ₐ[K] ℂ) {p a : ℕ} [hp : Fact p.Prime]
    {x : QADuality.Fraction.RatRing p (AddMonoid.End (QADuality.Tors A p a K))}
    (P : QADuality.Projection A T j x)
    (φ : SAV.GK K →* Indices p a) (hc : IsLocallyConstant φ)
    {t d : ℕ} (hd : 0 < d) (ctrl : Bounds.Control A T d)
    (I : Index P.first.operator t) (hi : I.Invariant (P.action φ hc))
local notation "E" => QADuality.param A p a K
local notation "Q" => QADuality.Projection.frame P φ hc hd ctrl I hi

theorem frame_returns (θ : SAV.GK K →* Indices p a) (ht : IsLocallyConstant θ) (i : Point) :
    LocalReturns A T j φ hc Q θ ht i := by
  constructor
  · apply Kummer.effective
    have eq : (Q).one.back.comp (Q).one.out = (E^t)*P.first.e :=
      AddMonoidHom.ext (P.first_back_out φ hc hd ctrl I hi)
    rw [eq]
    exact (QADuality.Effective.parameter.pow t).mul P.arithmetic.left
  · apply Kummer.effective
    have eq : (Q).two.back.comp (Q).two.out = P.second.e :=
      AddMonoidHom.ext (P.second_back_out φ hc hd ctrl I hi)
    rw [eq]
    exact P.arithmetic.right

end QACorner.Lattice
#print axioms QACorner.Lattice.frame_returns
