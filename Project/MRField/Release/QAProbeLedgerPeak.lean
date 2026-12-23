import MRField.Release.QAProbeLedgerSharp
import MRField.Release.QAProbeLedgerModel

/-! An extra digit fits in the actual precision selected by the
host for the quotient tower, including when the lower cost is zero. -/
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
    (P : Projection A T j u) (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ)
    {t d : ℕ} (hd : 0 < d) (ctrl : Bounds.Control A T d)
    {s l colors e : ℕ} {Λ : Type}
    (D₀ : Data (Coeff.pi p a) s l colors Λ ↥P.direct.lattice ↥P.opposite.lattice)
    (z : Candidate (fun g => P.direct.representation g) (fun g => P.opposite.representation g) D₀ e)

local notation "L₁" => D₀.P z.T z.c z.B
local notation "L₂" => D₀.Q z.T z.c z.B
local notation "I" => workingIndex P.direct L₁ (s+1)
local notation "hi" => working_invariant P.direct L₁ z.first_stable φ hc (s+1)

variable {b₀ : ℕ} (M : Matched.Model P
    (workingIndex P.direct (D₀.P z.T z.c z.B) (s+1)) b₀)
local notation "T₀" => Matched.test P D₀ z M
local notation "H₀" => Matched.division P D₀ z M

theorem peak_le : (H₀).h ≤ b₀ + (s+1) :=
  sharp (b := b₀) (f := M.mapTo) P.opposite.regular M.space.subtype M.map_val
    (show multiples ϖ (s+1) (↥P.opposite.lattice) ≤ L₂ from le_sup_right) z.live H₀

variable (stable : ∀ g, ∀ y ∈ M.space, P.opposite.representation g y ∈ M.space)

theorem dual_room (he : 0 < e) {q : ℕ} (budget : b₀ + (s+1) + e ≤ q) :
    (second P D₀ z M stable).exponent + 1 ≤ q :=
  (Nat.add_le_add (peak_le P D₀ z M) he).trans budget

end QAProbe.Ledger.Model
#print axioms QAProbe.Ledger.Model.peak_le
#print axioms QAProbe.Ledger.Model.dual_room
