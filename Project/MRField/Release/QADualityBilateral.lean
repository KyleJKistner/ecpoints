import MRField.Release.QADualityConstituent
import MRField.Release.QADualityDualSimple

/-!
# The full adjoint system of simple constituents

The second family has the same index set, with the actual Rosati
adjoints. Simplicity follows over the given coefficient field by
using the entire commutant, with no absolute irreducibility input.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
namespace QADuality.Betti
open AlgebraicGeometry CategoryTheory Matrix OAI.NumberTheory.Transcendence
open Groups RSys MumfordTate Arith.Local AGp
open MRScout MRScout.Abelian
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize
variable {K : IntermediateField ℚ ℂ} [NumberField K] {n : Type} [DecidableEq n] [Fintype n]
  {X : Sys K n} {M : MHS n} (A : SAV.AbVar K)
local notation "sK" => Sp.pt (algebraMap K ℂ)
variable (m : (group A).Mark (Sp.pt (algebraMap K ℂ)) n) (hi : m.Integral)
    (hc : X.ArithmeticComparison) {p a : ℕ} [hp : Fact p.Prime]
local notation "F" => Cyclo.L p a
variable {A m hi hc} (S : Splitting A m hi hc p a) (B : Polarization A K)
local notation "φ" => marked A m hi p a
local notation "κ" => evaluate A p a K
local notation "P" => projected S B
local notation "c" => Comparison.embed p a (m.int hi)
local notation "W" => Comparison.space p a (m.int hi)
local notation "ρ" => model hc p a
local notation "Y" => QAInterp.Trace A p a
local notation "ℓ" => Comparison.prime p
local notation "τ" => Dagger.adjoint (p := p) (a := a) B.emb B.positive
local notation "inj" => Comparison.evaluate_injective p a m hi

variable (hh : X.HasMHS RI.hod M) (hk : M.F 0 = LinearMap.ker m.period)
    (read : Digits.Reads (⟨p,hp.out⟩ : Nat.Primes) X (m.int hi))
    (hr : Reductive X.group)

include hh hk read hr in
theorem adjoint_simple (i : S.I) :
    Constituents.Simple ρ (LinearMap.range (φ (τ (S.element i)))) := by
  let : Module.Finite ℚ_[p] F := Module.Finite.of_basis (Cyclo.basis p a).basis
  let : Algebra.IsAlgebraic ℚ_[ℓ] F := Algebra.IsAlgebraic.of_finite ℚ_[p] F
  exact Constituents.adjoint_simple φ τ (Commutant.semisimple hc ℓ hr)
    (faithful A m hi F) (commutant A m hi hc ℓ F hh hk read)
    (Comparison.commutes p a m hi hc read)
    (Dagger.map_zero B.emb B.positive inj)
    (Dagger.reverse_mul B.emb B.positive inj)
    (Dagger.involutive B.emb B.positive inj)
    (S.square i) (S.simple i)

include hh hk read hr in
theorem opposite_simple (i : S.I) : Constituents.Simple ρ (W (P i).opposite) := by
  rw [opposite_span]
  exact adjoint_simple S B hh hk read hr i

def adjointFamily : Splitting A m hi hc p a where
  I := S.I
  finite := S.finite
  element i := τ (S.element i)
  square i := by
    change τ _ * τ _ = _
    rw [← Dagger.reverse_mul B.emb B.positive inj,(S.square i).eq]
  orthogonal i j ne := by
    rw [← Dagger.reverse_mul B.emb B.positive inj,S.orthogonal j i (Ne.symm ne),
      Dagger.map_zero B.emb B.positive inj]
  sum := by
    let f := Dagger.linear B.emb B.positive inj
    change ∑ i, f (S.element i) = 1
    rw [← map_sum,S.sum]
    exact Dagger.map_one B.emb B.positive inj
  equiv i := Comparison.commutes p a m hi hc read _
  simple := adjoint_simple S B hh hk read hr

theorem adjointFamily_apply (i : S.I) :
    (adjointFamily S B hh hk read hr).element i = τ (S.element i) := rfl

end QADuality.Betti
#print axioms QADuality.Betti.adjoint_simple
#print axioms QADuality.Betti.opposite_simple
#print axioms QADuality.Betti.adjointFamily
#print axioms QADuality.Betti.adjointFamily_apply
