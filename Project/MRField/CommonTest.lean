import MRField.FixedModel
import MRField.PossibleTable

/-! # Fix the test and both lattice readings before selecting a character -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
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
    {s l colors e : ℕ} {Λ : Type}
    (D₀ : Data (Coeff.pi p a) s l colors Λ ↥P.direct.lattice ↥P.opposite.lattice)
    (z : Candidate (fun g => P.direct.representation g) (fun g => P.opposite.representation g) D₀ e)

local notation "L₁" => D₀.P z.T z.c z.B
local notation "L₂" => D₀.Q z.T z.c z.B
local notation "I" => workingIndex P.direct L₁ (s+1)
local notation "hi" => working_invariant P.direct L₁ z.first_stable φ hc (s+1)
abbrev baseRead := workingReadings P.direct L₁ (b := s+1) le_sup_right
local notation "q₁" => baseRead P D₀ z


abbrev choiceAt := model P φ hc hd ctrl I hi

def standard := choiceAt P 1 (IsLocallyConstant.const 1) hd ctrl D₀ z

theorem at_char :
    standard P hd ctrl D₀ z = choiceAt P φ hc hd ctrl D₀ z :=
  same_model P 1 (IsLocallyConstant.const 1) hd ctrl I
    (working_invariant P.direct L₁ z.first_stable 1 (.const 1) (s+1)) φ hc hi

variable {b₀ : ℕ} (M : Model P
    (workingIndex P.direct (D₀.P z.T z.c z.B) (s+1)) b₀)

def division : Peak L₂ M.mapTo ϖ (b₀+(s+1)+e) :=
  Classical.choice (M.peak L₂ (r := s+1) le_sup_right z.live)

local notation "H" => division P D₀ z M

def test : z.Test p := testing M.cover M.kill q₁ M.reads H

theorem left_read (x : L₁) :
    (test P D₀ z M).x.val x = (q₁).cut 1 x := rfl

theorem right_read (y : L₂) :
    (test P D₀ z M).y.val y = M.reads.cut 1 ((H).divide y) := rfl

theorem scaled (y : L₂) :
    ϖ^(H).h • ((H).divide y).val = ϖ^b₀ • y.val :=
  (congrArg Subtype.val ((H).eq y)).trans (M.map_val _)

def fixed : z.Test p := test P D₀ z (standard P hd ctrl D₀ z)

theorem fixed_at :
    fixed P hd ctrl D₀ z = test P D₀ z (choiceAt P φ hc hd ctrl D₀ z) :=
  congrArg (test P D₀ z) (at_char P φ hc hd ctrl D₀ z)

end Matched
end MRField.FinitePair
#print axioms MRField.FinitePair.Matched.fixed
#print axioms MRField.FinitePair.Matched.fixed_at
#print axioms MRField.FinitePair.Matched.scaled
