import MRField.Release.QAProbeLedgerScale
import MRField.Release.QAProbeLedgerPeak
import MRField.Release.QAProbeLedgerEquivariant
import MRField.Release.QAInterpNativeProjection
import MRField.Release.QAInterpTarget
import MRField.Coherent

/-! Retractions on the actual selected direct and opposite towers.
The latter uses the compatible digit action of Matched.Dynamics. -/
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
local notation "X₀" => first P D₀ z M
local notation "L₀" => Lift.toLat (first P D₀ z M)

def first_scale : (X₀).ScaleAt φ hc ((L₀).action φ hc) where
  d := P.direct.l + (s+1)
  map := (L₀).scale
  carry := (L₀).scale_action φ hc
  full := (L₀).complete
  sep := (L₀).separates
  retract := (L₀).native_on_space φ hc

theorem first_budget {q : ℕ} (he : 0 < e) (bound : b₀ + (s+1) + e ≤ q) :
    (X₀).Budget q := by
  change 0 + 1 + ((s+1) - 0) ≤ q
  omega

variable (dyn : Matched.Dynamics P φ hc (first P D₀ z M).toLat M)
local notation "Y₀" => second P D₀ z M dyn.stable
local notation "inv" => Reflect.locally φ hc
local notation "bk" => Transfer.quotient_back M.i M.J b₀

theorem forward (g : GK k) (x : P.opposite.proj.e.range) :
    M.pass.out ((P.opposite.action φ⁻¹ inv).act g x) = dyn.β.act g (M.pass.out x) :=
  equivariant P.opposite M.pass bk φ⁻¹ inv (Y₀).toLat.rep (fun _ _ => rfl) dyn.act g x

def second_scale : (Y₀).ScaleAt φ⁻¹ inv dyn.β where
  d := P.opposite.l + b₀
  map := P.opposite.proj.scale.comp M.pass
  carry := QAInterp.Target.carries P.opposite M.pass bk φ⁻¹ inv
    (forward P φ hc D₀ z M dyn)
  full := QAInterp.Target.full P.opposite M.pass bk
  sep := QAInterp.Target.sep P.opposite M.pass bk
  retract := QAInterp.Target.on_target P.opposite M.pass bk φ⁻¹ inv

private theorem pay_second {x q : ℕ} (b : ℕ) (h : x+1 ≤ q) :
    x + 1 + (b-b) ≤ q := by omega

theorem second_budget (stable : M.stableSpace P) {q : ℕ}
    (he : 0 < e) (bound : b₀ + (s+1) + e ≤ q) :
    (second P D₀ z M stable).Budget q :=
  pay_second b₀ (dual_room P D₀ z M stable he bound)

end QAProbe.Ledger.Model
#print axioms QAProbe.Ledger.Model.first_scale
#print axioms QAProbe.Ledger.Model.first_budget
#print axioms QAProbe.Ledger.Model.forward
#print axioms QAProbe.Ledger.Model.second_scale
#print axioms QAProbe.Ledger.Model.second_budget
