import MRField.Release.ScoutCommutant
import OAI.NumberTheory.Transcendence.MumfordTate.G.Tests

/-!
The local character field may be ramified. Extend the fixed embedding,
then descend from the same complex representation using ssRep_of_map.
No extra theorem about semisimplicity under scalar extension is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace MRScout.Commutant
open Matrix OAI.NumberTheory.Transcendence Groups RSys MumfordTate Arith.Local
open scoped OAI.NumberTheory.Transcendence.MumfordTate
variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
    {X : Sys K n} (h : X.ArithmeticComparison) (ℓ : Nat.Primes)
    {k : Type} [Field k] [Algebra ℚ_[ℓ] k] [Algebra.IsAlgebraic ℚ_[ℓ] k]

theorem embed (ℓ : Nat.Primes) (k : Type) [Field k] [Algebra ℚ_[ℓ] k]
    [Algebra.IsAlgebraic ℚ_[ℓ] k] :
    ∃ i : k →+* ℂ, ∀ x, i (algebraMap ℚ_[ℓ] k x) = stdEmb ℓ x := by
  let := (stdEmb ℓ).toAlgebra
  let f : k →ₐ[ℚ_[ℓ]] ℂ := IsAlgClosed.lift
  exact ⟨f.toRingHom,f.commutes⟩

include h in
theorem adic_span [CharZero k] (A : Matrix n n k)
    (test : ∀ σ, A * (X.rhoAdic ℓ σ).val.map (algebraMap ℚ_[ℓ] k) =
      (X.rhoAdic ℓ σ).val.map (algebraMap ℚ_[ℓ] k) * A) :
    A ∈ Submodule.span k (generators X k) := by
  obtain ⟨i,hi⟩ := embed ℓ k
  exact span h ℓ (algebraMap ℚ_[ℓ] k) i hi A test

theorem semisimple (hr : Reductive X.group) :
    (toRep ((GeneralLinearGroup.map (algebraMap ℚ_[ℓ] k)).comp
      (h.etale.rhoAdicHom ℓ).toMonoidHom)).IsSemisimpleRepresentation := by
  obtain ⟨i,hi⟩ := embed ℓ k
  apply ssRep_of_map _ i
  have eq : (GeneralLinearGroup.map i).comp
      ((GeneralLinearGroup.map (algebraMap ℚ_[ℓ] k)).comp
      (h.etale.rhoAdicHom ℓ).toMonoidHom) = h.etale.rhoHom ℓ := by
    apply MonoidHom.ext
    intro σ
    refine Eq.trans ?_ (h.etale.map_rhoAdic ℓ σ)
    apply Units.ext
    ext u v
    exact hi _
  rw [eq]
  refine (ssRep_iff_of_repStable_iff (fun U => ?_)).mpr (hr.ssRep (coeffRegular_taut _))
  constructor
  · intro hu g
    exact matStable_etGroup hu ((h.etGroup_eq ℓ).ge g.prop)
  · intro hu σ
    exact hu ⟨_, X.rho_mem_group ℓ σ⟩

end MRScout.Commutant
#print axioms MRScout.Commutant.embed
#print axioms MRScout.Commutant.adic_span
#print axioms MRScout.Commutant.semisimple
