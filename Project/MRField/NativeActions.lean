import MRField.NativeLattices
import MRField.Release.QAProbeShapePair

/-! # The test pairing and both actions on the same arithmetic grid -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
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

local notation "W₁" => primary P D₀ z
local notation "M₀" => standard P hd ctrl D₀ z
local notation "W₂" => secondary P hd ctrl D₀ z
local notation "H" => division P D₀ z M₀
local notation "test₀" => fixed P hd ctrl D₀ z
local notation "bnd" => Loss.cost p a d + (P.l+(s+1)) + P.l
variable (x₀ : P.direct.lattice) (y₀ : P.opposite.lattice)


variable (v : z.View) {m : ℕ} (ht : a ≤ m)
local notation "S" => shape P hd ctrl D₀ z x₀ y₀ v ht

def form : (S).Form where
  d := bnd
  tower := (M₀).J
  f := (M₀).cover
  pairing _ _ := rfl

open MRField.Sampling MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells
open OAI.NumberTheory.Transcendence.Arith CFT NumberField Finset
open Experiment.Axes.Panel
variable {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  {s₀ : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a₀ b U ε : ℝ} {x i J : ℕ}
  {ex : Experiment s₀ c (atLayer A p a (m+1)) x U a₀ b i J ε}
  {r : ex.Axes l} (F : r.Panel ex.event) {N : ℕ} (Y₀ : F.Matrix N)
  (u₀ v₀ : Fin l → Fin N)

local notation "f₀" => form P hd ctrl D₀ z x₀ y₀ v ht
def actions : (S).Actions f₀ F Y₀ u₀ v₀ := by
  let ψ := atVertex (matrixGrid F v.z ht Y₀) u₀ v₀ false (insert v.z (v.plan test₀).J)
  have hψ : IsLocallyConstant ψ := signed_lc _ _ _
  let H₀ := (standard_dynamics P ψ hψ hd ctrl D₀ z).some
  exact {
    ρ := (W₁).action ψ hψ
    σ := H₀.β
    sx := (W₁).commutes ψ hψ
    sy := H₀.right
    first := fun g n x => ((W₁).at_twist ψ hψ g n x).symm
    second := fun g n x => (H₀.act g n x).symm
    paired := H₀.paired _
  }

end Matched
end MRField.FinitePair
#print axioms MRField.FinitePair.Matched.form
#print axioms MRField.FinitePair.Matched.actions
