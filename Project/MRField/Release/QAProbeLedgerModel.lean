import MRField.Release.QAProbeLedgerLift
import MRField.CommonTest

/-! Construct both lifts of the host Matched.test. The first is
the selected stable lattice itself. The second uses the actual
power divided out by Peak and the quotient lattice in the model. -/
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

def first : Lift P.direct (T₀).x where
  toLat := ⟨L₁,z.first_stable,s+1,le_sup_right⟩
  offset := 0
  exponent := 0
  move := LinearMap.id
  scale _ := rfl
  M := (I).space
  δ := (I).operator
  q := baseRead P D₀ z
  ξ := AddEquiv.refl _
  digit _ := rfl

variable (stable : ∀ g, ∀ y ∈ M.space, P.opposite.representation g y ∈ M.space)

def second : Lift P.opposite (T₀).y where
  toLat := ⟨M.space,stable,b₀,Transfer.inside _ M.pass⟩
  offset := b₀
  exponent := (H₀).h
  move := (H₀).divide
  scale y := (Matched.scaled P D₀ z M y).symm
  M := _
  δ := M.right
  q := M.reads
  ξ := AddEquiv.refl _
  digit _ := rfl

local notation "X₀" => first P D₀ z M
local notation "Y₀" => second P D₀ z M stable

theorem scale_bound : (Y₀).exponent ≤ b₀ + (s+1) + e := (H₀).bound

theorem selected_pair (x : level (X₀).δ 1) (y : level (Y₀).δ 1) :
    MRScout.Residue.add M.cover M.kill x y =
    (T₀).eval ((X₀).ξ x) ((Y₀).ξ y) := rfl

end QAProbe.Ledger.Model
#print axioms QAProbe.Ledger.Model.first
#print axioms QAProbe.Ledger.Model.second
#print axioms QAProbe.Ledger.Model.scale_bound
#print axioms QAProbe.Ledger.Model.selected_pair
