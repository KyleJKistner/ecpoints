import MRField.Release.QADualityBetti
import MRField.Release.QADualityFamily

/-!
# The geometric simple system over the actual character field

The action in this statement has the same source as the evaluation
homomorphism on primary torsion.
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

def marked (p a : ℕ) [Fact p.Prime] :
    RationalEnd A p a →+* Module.End (Cyclo.L p a) (n → Cyclo.L p a) :=
  action A m hi (Cyclo.L p a)

def model (p a : ℕ) [hp : Fact p.Prime] :=
  adic hc (⟨p,hp.out⟩ : Nat.Primes) (Cyclo.L p a)

abbrev Splitting (p a : ℕ) [Fact p.Prime] :=
  Constituents.System (marked A m hi p a) (model hc p a)

variable (hh : X.HasMHS RI.hod M) (hk : M.F 0 = LinearMap.ker m.period)
    (read : Digits.Reads (⟨p,hp.out⟩ : Nat.Primes) X (m.int hi))
    (hr : Reductive X.group)

include hh hk read hr in
theorem splitting (a : ℕ) : Nonempty (Splitting A m hi hc p a) := by
  let : Module.Finite ℚ_[p] (Cyclo.L p a) :=
    Module.Finite.of_basis (Cyclo.basis p a).basis
  let : Algebra.IsAlgebraic ℚ_[(⟨p,hp.out⟩ : Nat.Primes)] (Cyclo.L p a) :=
    Algebra.IsAlgebraic.of_finite ℚ_[p] (Cyclo.L p a)
  exact system A m hi hc (⟨p,hp.out⟩ : Nat.Primes) (Cyclo.L p a) hh hk read hr

variable {A m hi hc}
    (S : Splitting A m hi hc p a) (B : Polarization A K)

def projected (i : S.I) := Constituents.System.projection B.emb S B.positive i

omit [NumberField K] in
theorem projected_complete :
    ∃ N, (∀ i, (projected S B i).l ≤ N) ∧
      (∑ i, (param A p a K)^(N-(projected S B i).l) * (projected S B i).first.e =
        (param A p a K)^N) ∧
       ∑ i, (param A p a K)^(N-(projected S B i).l) * (projected S B i).second.e =
        (param A p a K)^N :=
  Constituents.System.complete B.emb S B.positive

end QADuality.Betti
#print axioms QADuality.Betti.marked
#print axioms QADuality.Betti.splitting
#print axioms QADuality.Betti.projected
#print axioms QADuality.Betti.projected_complete
