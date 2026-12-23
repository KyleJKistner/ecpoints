import MRField.FixedModel
import MRField.Release.QACornerLattice

/-! # A compatible pair of Galois actions at the selected character and every level -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2750000
set_option maxRecDepth 12600
namespace MRField.FinitePair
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
namespace Matched
variable {u : Fraction.RatRing p (AddMonoid.End (Tors A p a k))}
    (P : Projection A T j u) (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ)
    {t d : ℕ} (hd : 0 < d) (ctrl : Bounds.Control A T d)

    (W : Working P.direct)

local notation "ok" => working_invariant P.direct W.space W.stable φ hc W.loss
local notation "bnd" => Loss.cost p a d + (P.l + W.loss) + P.l
local notation "Q₀" => P.frame φ hc hd ctrl W.index ok
local notation "adj" => P.chart φ hc hd ctrl W.index ok
local notation "S" => model P φ hc hd ctrl W.index ok

def Model.stableSpace {s b : ℕ} {I : Index P.first.operator s} (M : Model P I b) :=
  ∀ g, ∀ x ∈ M.space, P.opposite.representation g x ∈ M.space

def Model.second {s b : ℕ} {I : Index P.first.operator s} (M : Model P I b)
    (stable : M.stableSpace P) : Working P.opposite where
  space := M.space
  stable := stable
  loss := b
  inside := Transfer.inside _ M.pass

structure Dynamics {b : ℕ} (M : Model P W.index b) where
  stable : M.stableSpace P
  β : DiscreteAction (GK k) (Target M.J b)
  right : β.stable M.right
  act : ∀ g n y, M.reads.value n
      (scalar p a ((φ⁻¹) g)⁻¹ • (M.second P stable).rep g y) =
    β.act g (M.reads.value n y)
  paired : ∀ r, QACorner.Paired M.cover (W.commutes φ hc) right r

local notation "law" => Primary.Frame.law Q₀ (Full.law A T j φ hc)

def dynamics : Dynamics P φ hc W S where
  stable := target_stable P φ hc hd ctrl W.index ok
  β := Pass.act bnd law
  right := Pass.stable bnd law
  act := at_action P φ hc hd ctrl W.index ok
  paired r := QACorner.Lattice.paired A T j φ hc r hd ctrl Q₀

theorem dynamics_at
    (M : Model P W.index bnd)
    (same : M = S) : Nonempty (Dynamics P φ hc W M) := by
  subst M
  exact ⟨dynamics P φ hc hd ctrl W⟩

end Matched
end MRField.FinitePair
#print axioms MRField.FinitePair.Matched.dynamics_at
