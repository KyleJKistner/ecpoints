import MRField.Release.Selmer.Comparison
import MRField.Release.Selmer.FibreCup
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# From residual duality to normalized dual bases

We test the original traced product against residual cycles. The two
duality inputs below say that it kills degree-zero boundaries and has
trivial left radical on cohomology. The contraction supplies the bases,
so neither input mentions a matrix. We only need to test degree-two
classes represented by integral cycles, since the contraction lifts them.

Separately, cup-one on the residual fibre identifies the reduction of
the projected block with that of the original product. No homotopy
interchanging the two cups over the coefficient ring is required.
-/

set_option autoImplicit false
noncomputable section

namespace Selmer.Comparison
open Matrix

variable {E ι C₀ C₁ C₂ C₃ : Type*} [CommRing E] [StarRing E]
  [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup C₂] [AddCommGroup C₃]
  [Module E C₀] [Module E C₁] [Module E C₂] [Module E C₃]
  {d : C₀ →ₗ[E] C₁} {δ : C₁ →ₗ[E] C₂} {g : C₂ →ₗ[E] C₃}
  {I : Ideal E} [Fintype ι] {M : Matrix ι ι E}

namespace Frame

/-- A square matrix over a field with trivial kernel has a two-sided inverse.
Solve for the columns of a right inverse, then cancel on the left. -/
private theorem unit_of_kernel {K : Type*} [Field K] [DecidableEq ι]
    (A : Matrix ι ι K) (h : ∀ v, A *ᵥ v = 0 → v = 0) : IsUnit A := by
  have hi : Function.Injective (Reduction.action A) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
  have hs := LinearMap.surjective_of_injective hi
  choose col hc using fun i : ι => hs (Pi.single i 1)
  let V : Matrix ι ι K := Matrix.of fun i j => col j i
  have hr : A * V = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.one_mulVec]
    exact hc i
  have hl : V * A = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    apply hi
    change A *ᵥ (V * A) *ᵥ _ = A *ᵥ (1 : Matrix ι ι K) *ᵥ _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← mul_assoc, hr, one_mul, mul_one]
  exact ⟨⟨A, V, hr, hl⟩, rfl⟩

variable [DecidableEq ι] (T : Reduction.Contraction d δ g (Reduction.action M)) (B : Cups δ)

omit [StarRing E] in
private theorem expand_vector (v : ι → E) :
    ∑ i, v i • (Pi.single i 1 : ι → E) = v := by
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- The columns of the original block record pairings with degree-one
generators. -/
theorem apply_unprojected (v : ι → E) (j : ι) :
    ((ofContraction T).A B *ᵥ v) j = B.P (T.i₂ v) ((ofContraction T).X j) := by
  change _ = B.P.flip ((ofContraction T).X j) (T.i₂ v)
  conv_rhs => rw [← expand_vector v, map_sum, map_sum]
  simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, AddMonoidHom.flip_apply,
    map_smul, B.pL, mul_comm]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem right_filtration (hs : ∀ s ∈ I, star s ∈ I)
    (y : C₂) {x : C₁} (hx : x ∈ I • (⊤ : Submodule E C₁)) : B.P y x ∈ I := by
  refine Submodule.smul_induction_on (p := fun z => B.P y z ∈ I) hx ?_ ?_
  · intro s h z _
    rw [B.pR]
    exact I.mul_mem_right _ (hs s h)
  · intro u v hu hv
    rw [map_add]
    exact I.add_mem hu hv

/-- Use the degree-one homotopy to extend vanishing on the chosen
generators to all cycles modulo the ideal. The boundary condition here
is independent of the middle chain identity. -/
private theorem test_cycles (hs : ∀ s ∈ I, star s ∈ I)
    (boundary : ∀ y, g y = 0 → ∀ z, B.P y (d z) ∈ I)
    (v : ι → E) (test : ∀ j, B.P (T.i₂ v) ((ofContraction T).X j) ∈ I)
    (x : C₁) (hx : δ x ∈ I • (⊤ : Submodule E C₂)) : B.P (T.i₂ v) x ∈ I := by
  have hy : g (T.i₂ v) = 0 := LinearMap.congr_fun T.incl_top v
  have he : T.i₁ (T.p₁ x) + d (T.s₁ x) + T.s₂ (δ x) = x :=
    LinearMap.congr_fun T.homotopy₁ x
  rw [← he, map_add, map_add]
  refine I.add_mem (I.add_mem ?_ (boundary _ hy _))
    (right_filtration B hs _ (Reduction.map_filtration T.s₂ hx))
  rw [← expand_vector (T.p₁ x), map_sum, map_sum]
  refine I.sum_mem fun j _ => ?_
  rw [map_smul, B.pR]
  exact I.mul_mem_left _ (test j)

omit [StarRing E] [DecidableEq ι] in
/-- A degree-two generator which becomes a boundary has zero residual
coordinates, by the projection and minimality. -/
private theorem vanishing_coordinates (hm : M.map (Ideal.Quotient.mk I) = 0)
    (v : ι → E) {z : C₁} (hz : T.i₂ v - δ z ∈ I • (⊤ : Submodule E C₂)) :
    (Ideal.Quotient.mk I) ∘ v = 0 := by
  have hp := Reduction.map_filtration T.p₂ hz
  have hp₂ : T.p₂ (T.i₂ v) = v := LinearMap.congr_fun T.retract₂ v
  have hδ : T.p₂ (δ z) = M *ᵥ T.p₁ z := LinearMap.congr_fun T.proj z
  rw [map_sub, hp₂, hδ] at hp
  funext i
  have hi := Reduction.map_filtration (LinearMap.proj i : (ι → E) →ₗ[E] E) hp
  change v i - (M *ᵥ T.p₁ z) i ∈ I * (⊤ : Ideal E) at hi
  rw [Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
    RingHom.map_mulVec, hm, Matrix.zero_mulVec, Pi.zero_apply, sub_zero] at hi
  exact hi

/-- Left nondegeneracy of the unprojected cohomological pairing implies
invertibility of its matrix in the two bases produced by the contraction. -/
theorem unit_of_nondegenerate [I.IsMaximal] (hs : ∀ s ∈ I, star s ∈ I)
    (hm : M.map (Ideal.Quotient.mk I) = 0)
    (boundary : ∀ y, g y = 0 → ∀ z, B.P y (d z) ∈ I)
    (radical : ∀ y, g y = 0 →
      (∀ x, δ x ∈ I • (⊤ : Submodule E C₂) → B.P y x ∈ I) →
      ∃ z, y - δ z ∈ I • (⊤ : Submodule E C₂)) :
    IsUnit (((ofContraction T).A B).map (Ideal.Quotient.mk I)) := by
  letI := Ideal.Quotient.field I
  apply unit_of_kernel
  intro w hw
  choose v hv using fun i => Ideal.Quotient.mk_surjective (w i)
  have he : (Ideal.Quotient.mk I) ∘ v = w := funext hv
  have test (j : ι) : B.P (T.i₂ v) ((ofContraction T).X j) ∈ I := by
    rw [← apply_unprojected, ← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_mulVec, he, hw]
    rfl
  obtain ⟨z, hz⟩ := radical (T.i₂ v) (LinearMap.congr_fun T.incl_top v)
    (test_cycles T B hs boundary v test)
  exact he.symm.trans (vanishing_coordinates T hm v hz)

end Frame

/-- Comparison with ordinary fibre triples over the residual ring.
The cup-one identities and the equivariance of the trace are required
only after reduction. The two compatibility identities for products
are for the original traced cups on cycles. -/
structure ResidualCup.{w} (I : Ideal E) [StarRing (E ⧸ I)] (g : C₂ →ₗ[E] C₃)
    (B : Cups δ) where
  fibre : FibreCup.Data.{w, _} (E ⧸ I)
  next : FibreCup.Next fibre
  homotopy : FibreCup.CupOne next
  a : C₁ →+ fibre.One
  b : C₂ →+ fibre.Two
  c : C₃ →+ next.Three
  comm₁ : ∀ x, fibre.d (a x) = b (δ x)
  comm₂ : ∀ y, next.d (b y) = c (g y)
  reduce₂ : ∀ r ∈ I, ∀ y, b (r • y) = 0
  products : ∀ x y, δ x ∈ I • (⊤ : Submodule E C₂) → g y = 0 →
    Ideal.Quotient.mk I (B.P y x) = fibre.P21 (b y) (a x) ∧
    Ideal.Quotient.mk I (B.Q x y) = fibre.P12 (a x) (b y)
  trace_star : ∀ x y, fibre.d x = 0 → next.d y = 0 →
    fibre.trace (homotopy.adjoint (fibre.cup21 y x)) = star (fibre.P21 y x)

variable [StarRing (E ⧸ I)] {B : Cups δ} {t : E}

/-- The two products reduce to a skew pair on the indicated cycles. -/
theorem ResidualCup.skew (R : ResidualCup I g B) {x : C₁} {y : C₂}
    (hx : δ x ∈ I • (⊤ : Submodule E C₂)) (hy : g y = 0) :
    Ideal.Quotient.mk I (B.Q x y) = -star (Ideal.Quotient.mk I (B.P y x)) := by
  have h₁ : R.fibre.d (R.a x) = 0 := by
    rw [R.comm₁]
    refine Submodule.smul_induction_on (p := fun w => R.b w = 0) hx
      (fun r hr w _ => R.reduce₂ r hr w) ?_
    intro u v hu hv
    rw [map_add, hu, hv, add_zero]
  have h₂ : R.next.d (R.b y) = 0 := by rw [R.comm₂, hy, map_zero]
  obtain ⟨hp,hq⟩ := R.products x y hx hy
  rw [hp, hq]
  exact R.homotopy.skew_cycles h₁ h₂ (R.trace_star _ _ h₁ h₂)

namespace Frame

variable (F : Frame δ M)

omit [StarRing E] [StarRing (E ⧸ I)] in
/-- Minimality makes every degree-one column a cycle after reduction. -/
theorem residual_cycle (hm : M.map (Ideal.Quotient.mk I) = 0) (j : ι) :
    δ (F.X j) ∈ I • (⊤ : Submodule E C₂) := by
  rw [F.columns]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem_smul (Normalize.zero_mod_iff.mp hm i j) Submodule.mem_top

/-- Projection fixes the reduced degree-two block entry by entry.
This does not use perfectness or nilpotence. -/
theorem projection_eq_unprojected (R : ResidualCup I g B)
    (hstar : ∀ s, Ideal.Quotient.mk I (star s) = star (Ideal.Quotient.mk I s))
    (ht : t + t = 1) (hm : M.map (Ideal.Quotient.mk I) = 0)
    (hy : ∀ i, g (F.Y i) = 0) :
    (Pairing.projection t (F.A B) (F.Q B)).map (Ideal.Quotient.mk I) =
      (F.A B).map (Ideal.Quotient.mk I) := by
  rw [Normalize.map_projection _ hstar]
  have hh : Ideal.Quotient.mk I t + Ideal.Quotient.mk I t = 1 := by
    rw [← map_add, ht, map_one]
  apply Matrix.ext
  intro j i
  simp only [Pairing.projection, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.conjTranspose_apply, Matrix.map_apply, A, Q, Matrix.of_apply, smul_eq_mul]
  rw [R.skew (F.residual_cycle hm j) (hy i), star_neg, star_star, sub_neg_eq_add,
    mul_add, ← add_mul, hh, one_mul]

variable [DecidableEq ι] {n : ℕ}

/-- Direct form for a frame with a known unprojected residual unit. -/
theorem normalized_of_unprojected (R : ResidualCup I g B)
    (hstar : ∀ s, Ideal.Quotient.mk I (star s) = star (Ideal.Quotient.mk I s))
    (ht : t + t = 1) (hI : I ^ n = ⊥) (hm : M.map (Ideal.Quotient.mk I) = 0)
    (hy : ∀ i, g (F.Y i) = 0)
    (hu : IsUnit ((F.A B).map (Ideal.Quotient.mk I))) :
    Normalize.Normalized I t (F.A B) (F.Q B) M
      (Pairing.projection t (F.A B) (F.Q B)) (F.matrix B t) := by
  apply F.normalized B ht hI _ hm
  rw [F.projection_eq_unprojected R hstar ht hm hy]
  exact hu

/-- No nilpotence is needed for residual invertibility of the projected
block. The given duality concerns only the original product. -/
theorem projected_unit_of_nondegenerate [I.IsMaximal]
    (T : Reduction.Contraction d δ g (Reduction.action M)) (R : ResidualCup I g B)
    (hstar : ∀ s, Ideal.Quotient.mk I (star s) = star (Ideal.Quotient.mk I s))
    (ht : t + t = 1) (hm : M.map (Ideal.Quotient.mk I) = 0)
    (boundary : ∀ y, g y = 0 → ∀ z, B.P y (d z) ∈ I)
    (radical : ∀ y, g y = 0 →
      (∀ x, δ x ∈ I • (⊤ : Submodule E C₂) → B.P y x ∈ I) →
      ∃ z, y - δ z ∈ I • (⊤ : Submodule E C₂)) :
    let L := ofContraction T
    IsUnit ((Pairing.projection t (L.A B) (L.Q B)).map (Ideal.Quotient.mk I)) := by
  have hs (s : E) (h : s ∈ I) : star s ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hstar, Ideal.Quotient.eq_zero_iff_mem.mpr h, star_zero]
  have hy (i : ι) : g ((ofContraction T).Y i) = 0 :=
    LinearMap.congr_fun T.incl_top (Pi.single i 1)
  dsimp only
  rw [(ofContraction T).projection_eq_unprojected R hstar ht hm hy]
  exact unit_of_nondegenerate T B hs hm boundary radical

/-- The contraction, residual cup-one calculation and ordinary residual
duality give normalization. In particular no unit or perfectness assumption
is made on either of the lifted pairing matrices. -/
theorem normalized_of_nondegenerate [I.IsMaximal]
    (T : Reduction.Contraction d δ g (Reduction.action M)) (R : ResidualCup I g B)
    (hstar : ∀ s, Ideal.Quotient.mk I (star s) = star (Ideal.Quotient.mk I s))
    (ht : t + t = 1) (hI : I ^ n = ⊥) (hm : M.map (Ideal.Quotient.mk I) = 0)
    (boundary : ∀ y, g y = 0 → ∀ z, B.P y (d z) ∈ I)
    (radical : ∀ y, g y = 0 →
      (∀ x, δ x ∈ I • (⊤ : Submodule E C₂) → B.P y x ∈ I) →
      ∃ z, y - δ z ∈ I • (⊤ : Submodule E C₂)) :
    let L := ofContraction T
    Normalize.Normalized I t (L.A B) (L.Q B) M
      (Pairing.projection t (L.A B) (L.Q B)) (L.matrix B t) :=
  (ofContraction T).normalized B ht hI
    (projected_unit_of_nondegenerate T R hstar ht hm boundary radical) hm

end Frame
end Selmer.Comparison

#print axioms Selmer.Comparison.Frame.unit_of_nondegenerate
#print axioms Selmer.Comparison.ResidualCup.skew
#print axioms Selmer.Comparison.Frame.projection_eq_unprojected
#print axioms Selmer.Comparison.Frame.normalized_of_unprojected
#print axioms Selmer.Comparison.Frame.projected_unit_of_nondegenerate
#print axioms Selmer.Comparison.Frame.normalized_of_nondegenerate
