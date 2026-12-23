import MRField.Release.ScoutFrame
import MRField.Release.ScoutTorsion
import OAI.NumberTheory.Transcendence.MixedTate.AV.HomProof
import OAI.NumberTheory.Transcendence.MixedTate.AV.ThetaWeil
import OAI.NumberTheory.Transcendence.MixedTate.AV.AppellProof
import OAI.NumberTheory.Transcendence.MixedTate.AV.XConnectivity
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.Chow
import OAI.NumberTheory.Transcendence.Geo.An.ParamSmooth
import OAI.NumberTheory.Transcendence.Geo.An.CutOut
import OAI.NumberTheory.Transcendence.Geo.An.Algebraize

/-!
Small part of the dependency chain of OAI's PeriodsAndApproximation.
Each class comes with a proof here. No global instances are installed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6800
namespace MRScout.Analytic
open AlgebraicGeometry CategoryTheory Matrix OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Analytic AGp
open Groups RSys MumfordTate MRScout.Realize MRScout.Abelian
open scoped OAI.NumberTheory.Transcendence.MumfordTate

theorem exponential : ExpTheory :=
  ExpTheory.assemblyStep (@FibreConnectivity.assemblyStep Connectivity.assemblyStep)

theorem algebraize : AlgebraizeMap :=
  @AlgebraizeMap.assemblyStep
    (@AlgebraizeEmbedding.assemblyStep SmoothChow.assemblyStep ParamSmooth.assemblyStep)

theorem morphisms : HomTheory := @HomTheory.assemblyStep exponential algebraize

theorem pairing : WeilTheory :=
  @WeilTheory.assemblyStep exponential (@AppellTheory.assemblyStep exponential) algebraize

theorem form {k : Type} [Field k] (A : SAV.AbVar k) (s : (Sp k).pt ℂ) :
    ∃ P : (group A).Riemann s, P.Weil ∧ P.ratForm.Nondegenerate := by
  let : ExpTheory := exponential
  let : WeilTheory := pairing
  obtain ⟨P,hP⟩ := WeilTheory.exists_weil (abVar A) s
  exact ⟨P,hP,P.ratForm_nondegenerate (abVar A)⟩

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
  {X : Sys K n} {M : MHS n}
local notation "sK" => Sp.pt (algebraMap K ℂ)

theorem commutant (A : SAV.AbVar K) (hc : X.ArithmeticComparison)
    (m : (group A).Mark sK n) (h : Chart X (group A) sK M m.period)
    (ℓ : Nat.Primes) {k : Type} [Field k] [CharZero k] [Algebra ℚ_[ℓ] k]
    [Algebra.IsAlgebraic ℚ_[ℓ] k] (P : Matrix n n k)
    (test : ∀ σ, P * (X.rhoAdic ℓ σ).val.map (algebraMap ℚ_[ℓ] k) =
      (X.rhoAdic ℓ σ).val.map (algebraMap ℚ_[ℓ] k) * P) :
    P ∈ Submodule.span k (betti m k) := by
  let : ExpTheory := exponential
  let : HomTheory := morphisms
  exact span_betti hc (abVar A) m h ℓ P test

end MRScout.Analytic
#print axioms MRScout.Analytic.exponential
#print axioms MRScout.Analytic.algebraize
#print axioms MRScout.Analytic.morphisms
#print axioms MRScout.Analytic.pairing
#print axioms MRScout.Analytic.form
#print axioms MRScout.Analytic.commutant
