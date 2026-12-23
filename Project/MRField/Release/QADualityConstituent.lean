import MRField.Release.QADualityFaithful
import MRField.Release.QADualityAnti

/-!
# Which images occur inside the full arithmetic trace lattice?

For each member of the fixed family, the two lattices are precisely
the preimages of the marked idempotent and its linear Rosati adjoint.
Their spans are the respective images.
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

theorem direct_represents (i : S.I) :
    Comparison.Represents p a (m.int hi) (P i).direct (φ (S.element i)) :=
  Comparison.represents_of_agrees (z := κ (S.element i))
    (Comparison.evaluate_action p a m hi _) (P i).scaled

theorem opposite_represents (i : S.I) :
    Comparison.Represents p a (m.int hi) (P i).opposite (φ (τ (S.element i))) :=
  Comparison.represents_of_agrees (z := κ (τ (S.element i)))
    (Comparison.evaluate_action p a m hi _) (Dagger.scaled B.emb B.positive (S.element i) (P i))

theorem direct_mem (i : S.I) (x : Y) :
    x ∈ (P i).direct.lattice ↔ c x ∈ LinearMap.range (φ (S.element i)) := by
  apply (direct_represents S B i).preimage
  rw [← map_mul,(S.square i).eq]

theorem opposite_mem (i : S.I) (x : Y) :
    x ∈ (P i).opposite.lattice ↔ c x ∈ LinearMap.range (φ (τ (S.element i))) := by
  apply (opposite_represents S B i).preimage
  rw [← map_mul,← Dagger.reverse_mul B.emb B.positive inj,(S.square i).eq]

theorem direct_span (i : S.I) :
    W (P i).direct = LinearMap.range (φ (S.element i)) :=
  (direct_represents S B i).image

theorem opposite_span (i : S.I) :
    W (P i).opposite = LinearMap.range (φ (τ (S.element i))) :=
  (opposite_represents S B i).image

theorem direct_simple (i : S.I) : Constituents.Simple ρ (W (P i).direct) := by
  rw [direct_span]
  exact S.simple i

end QADuality.Betti
#print axioms QADuality.Betti.direct_represents
#print axioms QADuality.Betti.opposite_represents
#print axioms QADuality.Betti.direct_mem
#print axioms QADuality.Betti.opposite_mem
#print axioms QADuality.Betti.direct_span
#print axioms QADuality.Betti.opposite_span
#print axioms QADuality.Betti.direct_simple
