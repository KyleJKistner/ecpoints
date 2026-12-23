import MRField.Release.QADualityChangedAction
import MRField.Release.QADualityCorrection
import MRField.Release.QADualityFrameDigits

/-!
# The two changed lattices inside the primary images

On the left we impose the index. On the right we take the inverse image
of the stationary radical under the coordinate isomorphism. Their finite
quotients carry precisely the two actions in the perfect pairing.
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

local notation "law" => Primary.Frame.law F (Full.law A T j φ hc)
local notation "α" => Primary.Frame.act₁ F
local notation "β" => Pass.act b law
local notation "L₀" => Pass.Law.left law
local notation "Π" => Primary.Frame.pairing F
local notation "B₀" => Primary.Frame.bound F bd

def corrector : Scale P.second.operator op b :=
  Lattices.correction Π C B₀

local notation "J" => P.corrector φ hc hd ctrl I hi

theorem corrector_out (z : P.second.e.range) :
    (J).out z = (cover).q ((C).iso z) := rfl

theorem corrector_back (z : P.second.e.range) :
    (J).back ((J).out z) = (P.second.operator^b) z :=
  Lattices.correction_back Π B₀ C z

theorem index_action (g : G) (z : P.first.e.range) :
    I.scale.out ((P.direct.action φ hc).act g z) = (α).act g (I.scale.out z) :=
  (I.carries (P.action φ hc) hi (P.direct.stable φ hc)).out g z

theorem chart_out (x : X) : (F).two.out x = (C).iso (P.opposite.proj.scale.out x) := by
  rw [P.right_map]
  rfl

theorem chart_action (g : G) (z : P.second.e.range) :
    (C).iso ((P.opposite.action φ⁻¹ invφ).act g z) = (F).act₂.act g ((C).iso z) := by
  obtain ⟨x,rfl⟩ := P.opposite.proj.scale.onto z
  exact (congrArg (C).iso ((P.opposite.carries φ⁻¹ invφ).out g x).symm).trans
    ((P.chart_out φ hc hd ctrl I hi _).symm.trans
      (((F).right.out g x).trans (congrArg ((F).act₂.act g) (P.chart_out φ hc hd ctrl I hi x))))

theorem corrector_action (g : G) (z : P.second.e.range) :
    (J).out ((P.opposite.action φ⁻¹ invφ).act g z) = (β).act g ((J).out z) :=
  congrArg (cover).q (P.chart_action φ hc hd ctrl I hi g z)

variable [NumberField k]
local notation "L" => Lattices.Readings.changed (Piece.readings P.direct) I.scale
local notation "R₁" => Lattices.Readings.changed (Piece.readings P.opposite) J

theorem changed_index_finite : Finite (P.direct.readings.digits I.scale r) :=
  P.direct.changed_finite I.scale I.composite r

theorem changed_radical_finite : Finite (P.opposite.readings.digits J r) :=
  P.opposite.changed_finite J (P.corrector_back φ hc hd ctrl I hi) r

theorem changed_index_crossed (x : G → U) (h : ∀ g, x g ∈ L)
    (hx : x ∈ P.direct.integral φ hc) :
    (level.action r L₀).crossed (P.direct.adjusted I.scale r x h) :=
  P.direct.adjusted_crossed I.scale φ hc α (P.index_action φ hc hd ctrl I hi) L₀ r x h hx

theorem changed_radical_crossed (y : G → W) (h : ∀ g, y g ∈ R₁)
    (hy : y ∈ P.opposite.integral φ⁻¹ invφ) :
    (level.action r H).crossed (P.opposite.adjusted J r y h) :=
  P.opposite.adjusted_crossed J φ⁻¹ invφ β (P.corrector_action φ hc hd ctrl I hi) H r y h hy

end Projection
end QADuality
#print axioms QADuality.Projection.corrector_back
#print axioms QADuality.Projection.index_action
#print axioms QADuality.Projection.corrector_action
#print axioms QADuality.Projection.changed_index_finite
#print axioms QADuality.Projection.changed_radical_finite
#print axioms QADuality.Projection.changed_index_crossed
#print axioms QADuality.Projection.changed_radical_crossed
