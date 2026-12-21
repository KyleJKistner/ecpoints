import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite certificates for bilinear pairings

A rectangular list of test evaluations can certify a whole quotient.
Only the dimension upper bound, not the choice of a basis, is required.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithDual.Audit
open Module LinearMap

variable {k X Y D : Type*} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup D] [Module k D]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scalar matrix can be normalized by row operations before supplying the data. -/
theorem surj_of_tests (T : X →ₗ[k] (ι → k))
    (x : ι → X) (pair : ∀ i j, T (x i) j = if i = j then 1 else 0) :
    Function.Surjective T := by
  intro f
  refine ⟨∑ i, f i • x i, ?_⟩
  ext j
  simp [Finset.sum_apply, pair, smul_eq_mul]

theorem dim_of_tests [FiniteDimensional k X] (T : X →ₗ[k] (ι → k))
    (x : ι → X) (pair : ∀ i j, T (x i) j = if i = j then 1 else 0) :
    Fintype.card ι ≤ finrank k X := by
  have e := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (surj_of_tests T x pair), finrank_top, finrank_pi] at e
  omega

theorem inj_of_tests [FiniteDimensional k X] (T : X →ₗ[k] (ι → k))
    (x : ι → X) (pair : ∀ i j, T (x i) j = if i = j then 1 else 0)
    (upper : finrank k X ≤ Fintype.card ι) : Function.Injective T := by
  have e : finrank k X = finrank k (ι → k) := by
    rw [finrank_pi]
    exact le_antisymm upper (dim_of_tests T x pair)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mpr (surj_of_tests T x pair)

/-- A rank certificate for an image, even if X is infinite dimensional. -/
theorem image_of_tests [FiniteDimensional k Y] (π : X →ₗ[k] Y) (T : Y →ₗ[k] (ι → k))
    (x : ι → X) (pair : ∀ i j, T (π (x i)) j = if i = j then 1 else 0) :
    Fintype.card ι ≤ finrank k (range π) :=
  dim_of_tests (T.domRestrict (range π)) (fun i => π.rangeRestrict (x i)) pair

/-- Finitely many tests separate the image of π. No finite-dimensionality
of the space of representatives X is needed. -/
theorem detect_projection [FiniteDimensional k Y] (π : X →ₗ[k] Y) (T : X →ₗ[k] (ι → k))
    (desc : ker π ≤ ker T) (x : ι → X)
    (pair : ∀ i j, T (x i) j = if i = j then 1 else 0)
    (upper : finrank k (range π) ≤ Fintype.card ι) :
    ker T ≤ ker π := by
  let R := (ker π).liftQ T desc
  let e := π.quotKerEquivRange
  letI := Module.Finite.of_injective e.toLinearMap e.injective
  have hinj : Function.Injective R :=
    inj_of_tests R (fun i => (ker π).mkQ (x i)) pair (e.finrank_eq.le.trans upper)
  intro t ht
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply hinj
  exact (LinearMap.mem_ker.mp ht).trans (map_zero R).symm

/-- Curried version for pairings with values in a separate coefficient space. -/
def testMap (b : X →ₗ[k] Y →ₗ[k] D) (I : D →ₗ[k] k) (y : ι → Y) :
    X →ₗ[k] (ι → k) :=
  LinearMap.pi (fun j => I ∘ₗ (LinearMap.applyₗ (R := k) (M₂ := D) (y j)) ∘ₗ b)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem testMap_apply (b : X →ₗ[k] Y →ₗ[k] D) (I : D →ₗ[k] k) (y : ι → Y)
    (x : X) (j : ι) : testMap b I y x j = I (b x (y j)) := rfl

theorem pair_injective [FiniteDimensional k X] (b : X →ₗ[k] Y →ₗ[k] D)
    (I : D →ₗ[k] k) (x : ι → X) (y : ι → Y)
    (pair : ∀ i j, I (b (x i) (y j)) = if i = j then 1 else 0)
    (upper : finrank k X ≤ Fintype.card ι) : Function.Injective b := by
  intro a c h
  apply inj_of_tests (testMap b I y) x pair upper
  ext j
  rw [testMap_apply,testMap_apply,h]

end Selmer.ArithDual.Audit
#print axioms Selmer.ArithDual.Audit.detect_projection
#print axioms Selmer.ArithDual.Audit.pair_injective
