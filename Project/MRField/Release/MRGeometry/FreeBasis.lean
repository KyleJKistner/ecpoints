import MRField.Release.MRGeometry.Read
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Arbitrary comparison bases

Only spanning and equivariance of the comparison are used. Invertibility
is the statement that a linear form which vanishes on every period tower
vanishes on the rational Tate module.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 6500
namespace MRGeometry
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Matrix Module Groups RSys MumfordTate MRScout.Fields MRScout.Digits QADuality QADuality.Adic
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical
attribute [local instance] MRScout.Analytic.exponential
variable {K : IntermediateField ℚ ℂ} [NumberField K] {A : SAV.AbVar K}
    {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}
variable (ℓ : Nat.Primes) (e : (n → ℤ) ≃ₗ[ℤ] MRScout.Digits.L A)
local notation "Y" => PTate (ℓ : ℕ) (A.Point (AlgebraicClosure K))
local notation "R" => ℚ_[ℓ]
variable {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
    (b : Basis n ℚ_[ℓ] (Dual ℚ_[ℓ] V))
    (ι : PTate (ℓ : ℕ) (A.Point (AlgebraicClosure K)) →+ V)

def transition : Matrix n n R :=
  Matrix.of fun i j => b i (ι (periodTower ℓ (e (Pi.single j 1))))

theorem transition_apply (lin : ∀ (c : ℤ_[ℓ]) (x : Y), ι (PTate.scale c x) = (c : R) • ι x)
    (x : Y) :
    transition ℓ e b ι *ᵥ coord ℓ e x = fun i => b i (ι x) := by
  obtain ⟨z,rfl⟩ := synthesize_surjective ℓ e x
  rw [coord_synthesize]
  funext i
  rw [synthesize,map_sum,map_sum]
  simp only [mulVec,dotProduct,transition,of_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [lin,map_smul,smul_eq_mul,mul_comm]

theorem transition_det (lin : ∀ (c : ℤ_[ℓ]) (x : Y), ι (PTate.scale c x) = (c : R) • ι x)
    (sp : Submodule.span R (Set.range ι) = ⊤) : (transition ℓ e b ι).det ≠ 0 := by
  intro h
  obtain ⟨v,nz,hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  have hz : ∑ i, v i • b i = 0 := by
    apply LinearMap.ext_on_range sp
    intro x
    have h0 : v ⬝ᵥ (transition ℓ e b ι *ᵥ coord ℓ e x) = 0 := by
      rw [dotProduct_mulVec,hv,zero_dotProduct]
    rw [transition_apply ℓ e b ι lin] at h0
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply,
      smul_eq_mul,dotProduct] using h0
  exact nz (funext (Fintype.linearIndependent_iff.mp b.linearIndependent v hz))

/-- The Galois representation on the period coordinates is conjugate
to the system representation by one invertible p-adic matrix. -/
def Related (X : Sys K n) : Prop :=
  ∃ C : GL n R, ∀ (g : GK K) (x : Y),
    C.val *ᵥ coord ℓ e (PTate.map (A.act (absolute K g)) x) =
      (X.rhoAdic ℓ g).val *ᵥ (C.val *ᵥ coord ℓ e x)

theorem dual_related (lin : ∀ (c : ℤ_[ℓ]) (x : Y), ι (PTate.scale c x) = (c : R) • ι x)
    (sp : Submodule.span R (Set.range ι) = ⊤)
    (hx : X.Etale) (T : GK K → V ≃ₗ[R] V)
    (matrix : ∀ g, pullMatrix b (T g⁻¹) = X.rhoAdic ℓ g)
    (act : ∀ (g : GK K) (x : Y), ι (PTate.map (A.act (absolute K g)) x) = T g (ι x)) :
    Related ℓ e X.dual := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ (transition_det ℓ e b ι lin sp),?_⟩
  intro g x
  have inv : pullMatrix b (T g) = (X.rhoAdic ℓ g)⁻¹ := by
    have a := matrix g⁻¹
    rw [inv_inv] at a
    exact a.trans (map_inv (hx.rhoAdicHom ℓ) g)
  change transition ℓ e b ι *ᵥ _ = _ *ᵥ (transition ℓ e b ι *ᵥ _)
  rw [transition_apply ℓ e b ι lin,transition_apply ℓ e b ι lin,hx.dual_rhoAdic,act]
  exact evaluate_dual b _ _ inv _

end MRGeometry
#print axioms MRGeometry.transition_apply
#print axioms MRGeometry.transition_det
#print axioms MRGeometry.dual_related
