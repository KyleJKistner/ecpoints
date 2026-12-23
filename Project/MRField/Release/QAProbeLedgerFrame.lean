import MRField.Release.QAProbeLedgerUnique
import MRField.Release.QAProbeLedgerCharts
import MRField.Release.QADualityAdjustedFrame
import MRField.Release.QACornerEffectiveFrame
import MRField.Release.QACornerFrameCups

/-! Cup tests for the fixed model. The upper character changes with
the old box. Uniqueness of the target action permits the arithmetic
frame at this character, while the lattice and readings stay fixed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 14500
namespace QAProbe.Ledger.Model
open MRField.FinitePair MRField.FinitePair.Matched
open QADuality
attribute [local instance 5000] QAInterp.pieceAdd QAInterp.pieceModule
open MRField Orbit SAV QAInterp MRChecks.Power MRScout.Lattice
open scoped Classical
variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k) {p a : ℕ} [hp : Fact p.Prime]
open MRChecks.Power MRChecks.Scored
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
variable {u : Fraction.RatRing p (AddMonoid.End (Tors A p a k))}

    (P : Projection A T j u) {ι : Type} [DecidableEq ι] {z : ι} {I : Finset ι}
    (η : Finset ι → GK k →* Indices p a)
    (hc : IsLocallyConstant (η (insert z I))) (ht : IsLocallyConstant (η ∅))
    {d : ℕ} (hd : 0 < d) (ctrl : Bounds.Control A T d) (W : QAInterp.Working P.direct)

local notation "φ" => η (insert z I)
local notation "θ" => η ∅
local notation "ok" => working_invariant P.direct W.space W.stable φ hc W.loss
local notation "bnd" => Loss.cost p a d + (P.l + W.loss) + P.l
local notation "F₀" => P.frame φ hc hd ctrl W.index ok
local notation "S" => Matched.model P φ hc hd ctrl W.index ok
local notation "dyn₀" => Matched.dynamics P φ hc hd ctrl W

variable {V₀ V₁ : Type} [AddCommGroup V₀] [AddCommGroup V₁]
    [Module (Coeff.O p a) V₀] [Module (Coeff.O p a) V₁]
    {C : QACorner.Facets (Coeff.pi p a) z I (GK k) V₀}
    {C' : QACorner.Facets (Coeff.pi p a) z I (GK k) V₁}
    (q : QACorner.Readings (Coeff.pi p a) V₀ W.index.operator)
    (cx : q.Compatible C (W.action (η (insert z I)) hc))

local notation "rad" => QACorner.radical (MRScout.Lattice.Primary.Frame.pairing F₀) bnd
local notation "old" => MRScout.Lattice.Scale.comp (MRScout.Lattice.Primary.Frame.two F₀) rad

theorem chart (x : X) :
    (old).out x = (P.opposite.proj.scale.comp (S).pass).out x :=
  congrArg (rad).out (P.chart_out φ hc hd ctrl W.index ok x)

theorem canonical_cups (r : QACorner.Readings ϖ V₁ (S).right)
    (cy : r.Compatible C' (dyn₀).β) (v : QACorner.Point) :
    QACorner.Sites.Cups A η hc ht (S).cover (S).kill W.scale
      (P.opposite.proj.scale.comp (S).pass) q r
      (q.projection (W.commutes φ hc) cx) (r.projection (dyn₀).right cy) v := by
  have top := QACorner.Lattice.frame_returns A T j P φ hc hd ctrl W.index ok φ hc v
  have low := QACorner.Lattice.frame_returns A T j P φ hc hd ctrl W.index ok θ ht v
  have cp := QACorner.Lattice.cups A T j η hc ht hd ctrl F₀ q r cx cy v top low
  have base := Ledger.unpower_cups A η hc ht (S).cover (S).kill W.scale old q r
    (q.projection (W.commutes φ hc) cx) (r.projection (dyn₀).right cy) W.surjective bnd v cp
  exact Ledger.chart_cups A η hc ht (S).cover (S).kill W.scale old q r
    (q.projection (W.commutes φ hc) cx) (r.projection (dyn₀).right cy)
    (P.opposite.proj.scale.comp (S).pass) v (chart P η hc hd ctrl W) base

theorem model_cups (M : Matched.Model P W.index bnd) (same : M = S)
    (dyn : Matched.Dynamics P φ hc W M) (r : QACorner.Readings ϖ V₁ M.right)
    (cy : r.Compatible C' dyn.β) (v : QACorner.Point) :
    QACorner.Sites.Cups A η hc ht M.cover M.kill W.scale
      (P.opposite.proj.scale.comp M.pass) q r
      (q.projection (W.commutes φ hc) cx) (r.projection dyn.right cy) v := by
  subst M
  have e := unique P φ hc W S dyn dyn₀
  subst dyn
  exact canonical_cups P η hc ht hd ctrl W q cx r cy v

end QAProbe.Ledger.Model
#print axioms QAProbe.Ledger.Model.chart
#print axioms QAProbe.Ledger.Model.canonical_cups
#print axioms QAProbe.Ledger.Model.model_cups
