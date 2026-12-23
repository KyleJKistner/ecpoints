import MRField.Release.QADualityPTate
import OAI.AlgebraicGeometry.AbelianScheme.TateComparison.Rational
import OAI.AlgebraicGeometry.AbelianScheme.TateComparison.TateProducts

/-! # The host Tate sequences and OpenAI's Tate modules -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 7200
namespace MRGeometry
open QADuality
open OAI.AlgebraicGeometry.AbelianScheme.TateComparison
open scoped TensorProduct
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] (p : ℕ) [hp : Fact p.Prime]

/-- The levels and the multiplication-by-p transition are unchanged. -/
def tate (M : Type) [AddCommGroup M] : PTate p M ≃+ Add.Tate.Module (H := M) p where
  toFun x := ⟨fun n => ⟨x.val n,PTate.killed x n⟩,fun n => Subtype.ext (x.prop.2 n)⟩
  invFun x := ⟨fun n => (x.val n).val,
    by exact ⟨by simpa using (show p^0 • (x.val 0).val = 0 from (x.val 0).prop),
      fun n => congrArg Subtype.val (x.prop n)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem tate_level (x : PTate p M) (n : ℕ) : ((tate p M x).val n).val = x.val n := rfl

theorem tate_map (f : M →+ N) (x : PTate p M) :
    tate p N (PTate.map f x) = Add.Tate.map p f (tate p M x) := rfl

theorem tate_scale (c : ℤ_[p]) (x : PTate p M) :
    tate p M (PTate.scale c x) = c • tate p M x := by
  refine Subtype.ext (funext fun n => ?_)
  change (tate p M (PTate.scale c x)).val n =
    PadicInt.toZModPow n c • (tate p M x).val n
  rw [← Scalars.read c n,Nat.cast_smul_eq_nsmul]
  rfl

abbrev RationalPoints (M : Type) [AddCommGroup M] :=
  ℚ_[p] ⊗[ℤ_[p]] Add.Tate.Module (H := M) p

def into_tate (η : M ≃+ N) : PTate p M →+ RationalPoints p N :=
  ((TensorProduct.mk ℤ_[p] ℚ_[p] (Add.Tate.Module (H := N) p) 1).toAddMonoidHom).comp
    ((TateProducts.Tate.mapEquiv p η).toAddEquiv.toAddMonoidHom.comp
      (tate p M).toAddMonoidHom)

theorem into_scale (η : M ≃+ N) (c : ℤ_[p]) (x : PTate p M) :
    into_tate p η (PTate.scale c x) = (c : ℚ_[p]) • into_tate p η x := by
  change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (TateProducts.Tate.mapEquiv p η) (tate p M (PTate.scale c x)) =
    (c : ℚ_[p]) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (TateProducts.Tate.mapEquiv p η) (tate p M x))
  rw [tate_scale,map_smul,← TensorProduct.smul_tmul,TensorProduct.smul_tmul']
  simp [Algebra.smul_def]

def on_tate (σ : N ≃+ N) : RationalPoints p N ≃ₗ[ℚ_[p]] RationalPoints p N :=
  LinearEquiv.baseChange ℤ_[p] ℚ_[p] _ _ (TateProducts.Tate.mapEquiv p σ)

theorem into_action (η : M ≃+ N) (σ : N ≃+ N) (g : M →+ M)
    (h : ∀ z, η (g z) = σ (η z)) (x : PTate p M) :
    into_tate p η (PTate.map g x) = on_tate p σ (into_tate p η x) := by
  have e : (TateProducts.Tate.mapEquiv p η) (tate p M (PTate.map g x)) =
      (TateProducts.Tate.mapEquiv p σ) ((TateProducts.Tate.mapEquiv p η) (tate p M x)) :=
    Subtype.ext (funext fun n => Subtype.ext (h (x.val n)))
  exact congrArg (fun z => (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] z) e

end MRGeometry
#print axioms MRGeometry.tate
#print axioms MRGeometry.tate_map
#print axioms MRGeometry.tate_scale
#print axioms MRGeometry.into_scale
#print axioms MRGeometry.into_action
