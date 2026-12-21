import Selmer.MixedCup
import Selmer.MixedModel
import Selmer.FibreKernel

/-!
# A common source with fixed residual coordinates

The differential and both parts of its contraction are chosen once.
The comparison below allows another ring and a fresh choice of
contraction. Only the ordinary global residual basis is fixed.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.MixedModel.Data
open ContinuousFibre Primitive ResidualRows Boundary Bar Subcomplex
  ResidualSplitting Reduction ScalarRealization ScalarRealization.Compact
variable {E k : Type*} [CommRing E] [Field k]
variable {V W Γ S ι : Type*} [StarRing E] [StarRing k]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module k W] [Group Γ]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {L : Γ →* Module.End E V} {L₀ : Γ →* Module.End k W}
  {F : Diagram A L N O} {G : Diagram A L₀ N O}
  {f : Translation.Form E V} {f₀ : Translation.Form k W}
  {χ : Γ →* E} {χ₀ : Γ →* k} {p : V →+ W}
  [Finite E]

variable {red : Chart.Transition p f χ f₀ χ₀ L L₀}
  {charts : Chart.Family p (RingHom.ker red.ρ) f χ f₀ χ₀ F G}
  (D : MixedModel.Data red charts)


open Matrix Comparison

variable [Fintype ι] [DecidableEq ι] (b : Basis ι k (GlobalSelmer G))

def Realizes (M : Matrix ι ι E) : Prop :=
  letI := RingHom.ker_isMaximal_of_surjective red.ρ red.surj
  ∃ h : (ι → E) →ₗ[E] F.X, ∃ T : Tail.Model
      F.differential₀ F.differential₁ charts.tail.g charts.tail.d
      (charts.tail.g ∘ₗ sectionMap (RingHom.ker red.ρ) charts.tail.g) (action M),
      Presentation.IsPresentation.{_,_,_,_,_,_,_,0,0} (RingHom.ker red.ρ) D.half h D.cups T ∧
      ∀ i, ∃ z : selmerCycles G, z.val = p ∘ (T.low.i₁ (Pi.single i 1)).val.1 ∧
        classOfGlobal G z = b i

theorem exists_realization [TrivialStar k] [Fintype S] [Module.Free E V] [Module.Finite E V] :
    ∃ M : Matrix ι ι E, D.Realizes b M := by
  obtain ⟨h,M,T,m,r⟩ := D.presentation b
  exact ⟨M,h,T,m,r⟩

end Selmer.MixedModel.Data
#print axioms Selmer.MixedModel.Data.exists_realization
