import MRField.Release.QADualityMarking
import MRField.Release.QADualityLift
import MRField.Release.ScoutShort
import MRField.Release.ScoutSemisimple

/-!
# The commutant gives a finite family over the given coefficient field

The hypotheses are those of the one-prime comparison route and
reductivity. No choice of decomposition or projected endomorphism
is an input. The summand equations hold in the tensor algebra itself.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
namespace QADuality.Betti
open AlgebraicGeometry CategoryTheory Matrix OAI.NumberTheory.Transcendence
open Groups RSys MumfordTate Arith.Local AGp
open MRScout MRScout.Abelian
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical TensorProduct
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize
variable {K : IntermediateField ℚ ℂ} [NumberField K] {n : Type} [DecidableEq n] [Fintype n]
  {X : Sys K n} {M : MHS n} (A : SAV.AbVar K)
local notation "sK" => Sp.pt (algebraMap K ℂ)
variable (m : (group A).Mark (Sp.pt (algebraMap K ℂ)) n) (hi : m.Integral)
    (hc : X.ArithmeticComparison) (ℓ : Nat.Primes)
variable (F : Type) [Field F] [CharZero F]

local instance (priority := high) : Algebra ℤ (CategoryTheory.End (group A)) :=
  Ring.toIntAlgebra _

def action :
    F ⊗[ℤ] CategoryTheory.End (group A) →+* Module.End F (n → F) :=
  Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp
    (ScalarMatrix.extend (Periods.matrix A m hi) F).toRingHom

theorem faithful : Function.Injective (action A m hi F) :=
  Matrix.toLinAlgEquiv'.injective.comp (Periods.faithful_extend A m hi F)

theorem range :
    Submodule.span F (Realize.betti m F) ≤
      (ScalarMatrix.extend (Periods.matrix A m hi) F).range.toSubmodule := by
  apply ScalarMatrix.span
  rintro _ ⟨f,R,hr,rfl⟩
  exact ⟨f,Periods.mapped A m hi F f hr⟩

variable [Algebra ℚ_[ℓ] F] [Algebra.IsAlgebraic ℚ_[ℓ] F]

def adic : Representation F (GK K) (n → F) :=
  toRep ((GeneralLinearGroup.map (algebraMap ℚ_[ℓ] F)).comp
    (hc.etale.rhoAdicHom ℓ).toMonoidHom)

theorem adic_apply (g : GK K) :
    adic hc ℓ F g = Matrix.toLinAlgEquiv' ((X.rhoAdic ℓ g).val.map (algebraMap ℚ_[ℓ] F)) :=
  rfl

variable (hh : X.HasMHS RI.hod M) (hk : M.F 0 = LinearMap.ker m.period)
    (read : Digits.Reads ℓ X (m.int hi))
include hh hk read

theorem commutant (u : Module.End F (n → F)) (test : ∀ g, Commute u (adic hc ℓ F g)) :
    u ∈ Set.range (action A m hi F) := by
  let Q := Matrix.toLinAlgEquiv'.symm u
  have eq : Matrix.toLinAlgEquiv' Q = u := Matrix.toLinAlgEquiv'.apply_symm_apply u
  have mem : Q ∈ Submodule.span F (Realize.betti m F) := by
    apply OnePrime.span_short A hc m hi hh hk ℓ read
    intro g
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_mul,map_mul,eq,← adic_apply hc ℓ F g]
    exact (test g).eq
  obtain ⟨b,hb⟩ := range A m hi F mem
  exact ⟨b,(congrArg (Matrix.toLinAlgEquiv' : Matrix n n F ≃ₐ[F] _) hb).trans eq⟩

theorem system (hr : Reductive X.group) :
    Nonempty (Constituents.System (action A m hi F) (adic hc ℓ F)) :=
  Constituents.lift _ (Commutant.semisimple hc ℓ hr) (faithful A m hi F)
    (commutant A m hi hc ℓ F hh hk read)

end QADuality.Betti
#print axioms QADuality.Betti.faithful
#print axioms QADuality.Betti.commutant
#print axioms QADuality.Betti.system
