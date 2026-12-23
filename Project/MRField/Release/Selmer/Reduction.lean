import Mathlib.Algebra.Module.Projective
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Ideal.Operations

/-!
# Cancelling the elementary summands of a four-term complex

The inputs are lifted generators giving a decomposition *modulo* a nilpotent
ideal. No splitting over the coefficient ring is assumed. The construction
retains chosen representatives modulo that ideal and gives explicit chain
maps and a homotopy. Tensoring those maps works without flatness.

This is the algebraic reduction once one has a four-term projective model
and residual generators. It does not establish those arithmetic inputs.
-/

set_option autoImplicit false
noncomputable section

namespace Selmer.Reduction

open scoped TensorProduct

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {I : Ideal R} {n : ℕ}

/-- Injectivity and surjectivity after reduction modulo an ideal, in terms
of representatives. -/
def BijectiveMod (I : Ideal R) (f : M →ₗ[R] N) : Prop :=
  (∀ x, f x ∈ I • (⊤ : Submodule R N) → x ∈ I • (⊤ : Submodule R M)) ∧
  ∀ y, ∃ x, y - f x ∈ I • (⊤ : Submodule R N)

/-- A linear map with image in the first filtration step increases the
filtration by one at every level, also for modules of infinite rank. -/
theorem raise_filtration {f : M →ₗ[R] N}
    (hf : ∀ x, f x ∈ I • (⊤ : Submodule R N)) {x : M}
    (hx : x ∈ I ^ n • (⊤ : Submodule R M)) :
    f x ∈ I ^ (n + 1) • (⊤ : Submodule R N) := by
  rw [pow_succ, Submodule.mul_smul]
  have hr : Submodule.map f ⊤ ≤ I • (⊤ : Submodule R N) := by
    rintro _ ⟨y, _, rfl⟩
    exact hf y
  have hm := Submodule.mem_map_of_mem (f := f) hx
  rw [Submodule.map_smul''] at hm
  exact Submodule.smul_mono le_rfl hr hm

theorem map_filtration (f : M →ₗ[R] N) {x : M} (hx : x ∈ I • (⊤ : Submodule R M)) :
    f x ∈ I • (⊤ : Submodule R N) := by
  have hm := Submodule.mem_map_of_mem (f := f) hx
  rw [Submodule.map_smul''] at hm
  exact Submodule.smul_mono le_rfl le_top hm

/-- A lift of the identity is bijective by finite successive approximation. -/
theorem lift_identity (hI : I ^ n = 0) (f : M →ₗ[R] M)
    (hf : ∀ x, x - f x ∈ I • (⊤ : Submodule R M)) : Function.Bijective f := by
  have step (k : ℕ) (x : M) (hx : x ∈ I ^ k • (⊤ : Submodule R M)) :
      x - f x ∈ I ^ (k + 1) • (⊤ : Submodule R M) :=
    raise_filtration (f := LinearMap.id - f) hf hx
  have finish (x : M) (hx : x ∈ I ^ n • (⊤ : Submodule R M)) : x = 0 := by
    simpa [hI, Ideal.zero_eq_bot] using hx
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have all (k : ℕ) : x ∈ I ^ k • (⊤ : Submodule R M) := by
      induction k with
      | zero => simp [Ideal.one_eq_top]
      | succ k ih => simpa [hx] using step k x ih
    exact finish x (all n)
  · intro x
    have all (k : ℕ) : ∃ y, x - f y ∈ I ^ k • (⊤ : Submodule R M) := by
      induction k with
      | zero => exact ⟨0, by simp [Ideal.one_eq_top]⟩
      | succ k ih =>
        obtain ⟨y, hy⟩ := ih
        refine ⟨y + (x - f y), ?_⟩
        rw [map_add, ← sub_sub]
        exact step k _ hy
    obtain ⟨y, hy⟩ := all n
    exact ⟨y, (sub_eq_zero.mp (finish _ hy)).symm⟩

/-- Lift the inverse on the projective target. Both composites are
identities modulo the ideal, hence invertible. No rank bound is used. -/
theorem lift_bijective [Module.Projective R N] (hI : I ^ n = 0)
    {f : M →ₗ[R] N} (hf : BijectiveMod I f) : Function.Bijective f := by
  let J := I • (⊤ : Submodule R N)
  have surj : Function.Surjective (J.mkQ.comp f) := by
    intro z
    obtain ⟨y, rfl⟩ := J.mkQ_surjective z
    obtain ⟨x, hx⟩ := hf.2 y
    exact ⟨x, ((Submodule.Quotient.eq J).mpr hx).symm⟩
  obtain ⟨g, hg⟩ := Module.projective_lifting_property _ J.mkQ surj
  have right (y : N) : y - f (g y) ∈ J :=
    (Submodule.Quotient.eq J).mp (LinearMap.congr_fun hg.symm y)
  have left (x : M) : x - g (f x) ∈ I • (⊤ : Submodule R M) :=
    hf.1 _ (by rw [map_sub]; exact right (f x))
  refine ⟨?_, ?_⟩
  · intro x y h
    exact (lift_identity hI (g.comp f) left).1 (congrArg g h)
  · intro y
    obtain ⟨z, hz⟩ := (lift_identity hI (f.comp g) right).2 y
    exact ⟨g z, hz⟩

variable {C₀ C₁ C₂ C₃ H K U : Type*}
  [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
  [AddCommGroup C₂] [Module R C₂] [AddCommGroup C₃] [Module R C₃]
  [AddCommGroup H] [Module R H] [AddCommGroup K] [Module R K]
  [AddCommGroup U] [Module R U]

/-- A deformation retraction of C₀ → C₁ → C₂ → C₃ onto H → K in degrees
one and two. The homotopy is written as i p + d s + s d = 1. -/
structure Contraction (d₀ : C₀ →ₗ[R] C₁) (d₁ : C₁ →ₗ[R] C₂)
    (d₂ : C₂ →ₗ[R] C₃) (D : H →ₗ[R] K) where
  i₁ : H →ₗ[R] C₁
  i₂ : K →ₗ[R] C₂
  p₁ : C₁ →ₗ[R] H
  p₂ : C₂ →ₗ[R] K
  s₁ : C₁ →ₗ[R] C₀
  s₂ : C₂ →ₗ[R] C₁
  s₃ : C₃ →ₗ[R] C₂
  d₁d₀ : d₁ ∘ₗ d₀ = 0
  d₂d₁ : d₂ ∘ₗ d₁ = 0
  incl : d₁ ∘ₗ i₁ = i₂ ∘ₗ D
  incl_top : d₂ ∘ₗ i₂ = 0
  proj : p₂ ∘ₗ d₁ = D ∘ₗ p₁
  proj_bot : p₁ ∘ₗ d₀ = 0
  retract₁ : p₁ ∘ₗ i₁ = LinearMap.id
  retract₂ : p₂ ∘ₗ i₂ = LinearMap.id
  homotopy₀ : s₁ ∘ₗ d₀ = LinearMap.id
  homotopy₁ : i₁ ∘ₗ p₁ + d₀ ∘ₗ s₁ + s₂ ∘ₗ d₁ = LinearMap.id
  homotopy₂ : i₂ ∘ₗ p₂ + d₁ ∘ₗ s₂ + s₃ ∘ₗ d₂ = LinearMap.id
  homotopy₃ : d₂ ∘ₗ s₃ = LinearMap.id

section Coordinates

/-- The three projections obtained by inverting a lifted change of basis. -/
private structure Coordinates (a : C₀ →ₗ[R] C₁) (b : H →ₗ[R] C₁)
    (c : U →ₗ[R] C₁) where
  l : C₁ →ₗ[R] C₀
  m : C₁ →ₗ[R] H
  r : C₁ →ₗ[R] U
  la : ∀ x, l (a x) = x
  lb : ∀ x, l (b x) = 0
  lc : ∀ x, l (c x) = 0
  ma : ∀ x, m (a x) = 0
  mb : ∀ x, m (b x) = x
  mc : ∀ x, m (c x) = 0
  decomp : ∀ x, a (l x) + (b (m x) + c (r x)) = x

private def coords {a : C₀ →ₗ[R] C₁} {b : H →ₗ[R] C₁} {c : U →ₗ[R] C₁}
    (h : Function.Bijective (a.coprod (b.coprod c))) : Coordinates a b c := by
  let e := LinearEquiv.ofBijective _ h
  have ha (x : C₀) : e.symm (a x) = (x, 0, 0) := by
    apply e.injective
    rw [e.apply_symm_apply]
    change a x = a x + (b 0 + c 0)
    simp
  have hb (x : H) : e.symm (b x) = (0, x, 0) := by
    apply e.injective
    rw [e.apply_symm_apply]
    change b x = a 0 + (b x + c 0)
    simp
  have hc (x : U) : e.symm (c x) = (0, 0, x) := by
    apply e.injective
    rw [e.apply_symm_apply]
    change c x = a 0 + (b 0 + c x)
    simp
  exact {
    l := LinearMap.fst R _ _ ∘ₗ e.symm.toLinearMap
    m := LinearMap.fst R _ _ ∘ₗ LinearMap.snd R _ _ ∘ₗ e.symm.toLinearMap
    r := LinearMap.snd R _ _ ∘ₗ LinearMap.snd R _ _ ∘ₗ e.symm.toLinearMap
    la := fun x => congrArg Prod.fst (ha x)
    lb := fun x => congrArg Prod.fst (hb x)
    lc := fun x => congrArg Prod.fst (hc x)
    ma := fun x => congrArg (fun z => z.2.1) (ha x)
    mb := fun x => congrArg (fun z => z.2.1) (hb x)
    mc := fun x => congrArg (fun z => z.2.1) (hc x)
    decomp := fun x => e.apply_symm_apply x
  }

end Coordinates

variable {d₀ : C₀ →ₗ[R] C₁} {d₁ : C₁ →ₗ[R] C₂} {d₂ : C₂ →ₗ[R] C₃}
  {D : H →ₗ[R] K}

/-- The reduced basis of C₁ consists of boundaries, cycle representatives
and a complement. In C₂ use the images of that complement as the first
block. The last block maps isomorphically onto C₃ modulo I. -/
structure ResidualSplitting (I : Ideal R) (d₀ : C₀ →ₗ[R] C₁)
    (d₁ : C₁ →ₗ[R] C₂) (d₂ : C₂ →ₗ[R] C₃) (h : H →ₗ[R] C₁)
    (u : U →ₗ[R] C₁) (k : K →ₗ[R] C₂) (v : C₃ →ₗ[R] C₂) : Prop where
  basis₁ : BijectiveMod I (d₀.coprod (h.coprod u))
  basis₂ : BijectiveMod I ((d₁ ∘ₗ u).coprod (k.coprod v))
  basis₃ : BijectiveMod I (d₂ ∘ₗ v)
  cycle₁ : ∀ x, d₁ (h x) ∈ I • (⊤ : Submodule R C₂)
  cycle₂ : ∀ y, d₂ (k y) ∈ I • (⊤ : Submodule R C₃)

section Cancellation

variable [Module.Projective R C₁] [Module.Projective R C₂] [Module.Projective R C₃]
  {h : H →ₗ[R] C₁} {u : U →ₗ[R] C₁} {k : K →ₗ[R] C₂} {v : C₃ →ₗ[R] C₂}

/-- Cancel all three elementary pairs at once. The corrected inclusions
lift the specified representatives, even if the original lifts fail to
be cycles. -/
theorem minimal_model_with_lifts (hI : I ^ n = 0)
    (z₁ : d₁ ∘ₗ d₀ = 0) (z₂ : d₂ ∘ₗ d₁ = 0)
    (B : ResidualSplitting I d₀ d₁ d₂ h u k v) :
    ∃ D : H →ₗ[R] K, (∀ x, D x ∈ I • (⊤ : Submodule R K)) ∧
      ∃ T : Contraction d₀ d₁ d₂ D,
        (∀ x, h x - T.i₁ x ∈ I • (⊤ : Submodule R C₁)) ∧
        (∀ y, k y - T.i₂ y ∈ I • (⊤ : Submodule R C₂)) := by
  let X := coords (lift_bijective hI B.basis₁)
  let Y := coords (lift_bijective hI B.basis₂)
  let e := LinearEquiv.ofBijective _ (lift_bijective hI B.basis₃)
  let s₂ := u ∘ₗ Y.l
  let s₃ := v ∘ₗ e.symm.toLinearMap
  let i₁ := h - s₂ ∘ₗ d₁ ∘ₗ h
  let i₂ := k - s₃ ∘ₗ d₂ ∘ₗ k
  let D := Y.m ∘ₗ d₁ ∘ₗ h
  have zero₁ (x : C₀) : d₁ (d₀ x) = 0 := LinearMap.congr_fun z₁ x
  have zero₂ (x : C₁) : d₂ (d₁ x) = 0 := LinearMap.congr_fun z₂ x
  have undo (x : C₃) : s₃ (d₂ (v x)) = v x := congrArg v (e.symm_apply_apply x)
  have sec (x : C₃) : d₂ (s₃ x) = x := e.apply_symm_apply x
  have kill (x : U) : Y.m (d₁ (u x)) = 0 := Y.ma x
  have undo' (x : U) : s₂ (d₁ (u x)) = u x := congrArg u (Y.la x)
  have proj (x : C₁) : Y.m (d₁ x) = D (X.m x) := by
    calc
      _ = Y.m (d₁ (d₀ (X.l x) + (h (X.m x) + u (X.r x)))) := by rw [X.decomp]
      _ = _ := by simp [map_add, zero₁, kill, D]
  have split₁ (x : C₁) : i₁ (X.m x) + d₀ (X.l x) + s₂ (d₁ x) = x := by
    have aux : s₂ (d₁ x) = s₂ (d₁ (h (X.m x))) + u (X.r x) := by
      calc
        _ = s₂ (d₁ (d₀ (X.l x) + (h (X.m x) + u (X.r x)))) := by rw [X.decomp]
        _ = _ := by simp [zero₁, undo']
    rw [aux]
    change h (X.m x) - s₂ (d₁ (h (X.m x))) + _ + _ = x
    rw [add_comm _ (d₀ _), add_assoc, ← add_assoc (_ - _) _, sub_add_cancel, X.decomp]
  have split₂ (y : C₂) : i₂ (Y.m y) + d₁ (s₂ y) + s₃ (d₂ y) = y := by
    have aux : s₃ (d₂ y) = s₃ (d₂ (k (Y.m y))) + v (Y.r y) := by
      calc
        _ = s₃ (d₂ ((d₁ ∘ₗ u) (Y.l y) + (k (Y.m y) + v (Y.r y)))) := by rw [Y.decomp]
        _ = _ := by simp [zero₂, undo]
    rw [aux]
    change k (Y.m y) - s₃ (d₂ (k (Y.m y))) + (d₁ ∘ₗ u) (Y.l y) + _ = y
    rw [add_comm _ ((d₁ ∘ₗ u) _), add_assoc, ← add_assoc (_ - _) _, sub_add_cancel, Y.decomp]
  have incl (x : H) : d₁ (i₁ x) = i₂ (D x) := by
    change d₁ (h x - s₂ (d₁ (h x))) = i₂ (Y.m (d₁ (h x)))
    rw [map_sub, sub_eq_iff_eq_add]
    simpa [zero₂] using (split₂ (d₁ (h x))).symm
  have top (y : K) : d₂ (i₂ y) = 0 := by
    change d₂ (k y - s₃ (d₂ (k y))) = 0
    rw [map_sub, sec, sub_self]
  have ret₁ (x : H) : X.m (i₁ x) = x := by
    change X.m (h x - u _) = x
    rw [map_sub, X.mc, X.mb, sub_zero]
  have ret₂ (y : K) : Y.m (i₂ y) = y := by
    change Y.m (k y - v _) = y
    rw [map_sub, Y.mc, Y.mb, sub_zero]
  let T : Contraction d₀ d₁ d₂ D := {
    i₁, i₂, p₁ := X.m, p₂ := Y.m, s₁ := X.l, s₂, s₃
    d₁d₀ := z₁
    d₂d₁ := z₂
    incl := LinearMap.ext incl
    incl_top := LinearMap.ext top
    proj := LinearMap.ext proj
    proj_bot := LinearMap.ext X.ma
    retract₁ := LinearMap.ext ret₁
    retract₂ := LinearMap.ext ret₂
    homotopy₀ := LinearMap.ext X.la
    homotopy₁ := LinearMap.ext split₁
    homotopy₂ := LinearMap.ext split₂
    homotopy₃ := LinearMap.ext sec
  }
  refine ⟨D, fun x => map_filtration Y.m (B.cycle₁ x), T, ?_, ?_⟩
  · intro x
    change h x - (h x - s₂ (d₁ (h x))) ∈ _
    rw [sub_sub_cancel]
    exact map_filtration s₂ (B.cycle₁ x)
  · intro y
    change k y - (k y - s₃ (d₂ (k y))) ∈ _
    rw [sub_sub_cancel]
    exact map_filtration s₃ (B.cycle₂ y)

/-- The two-term model, with zero differential after reduction. -/
theorem minimal_model (hI : I ^ n = 0) (z₁ : d₁ ∘ₗ d₀ = 0) (z₂ : d₂ ∘ₗ d₁ = 0)
    (B : ResidualSplitting I d₀ d₁ d₂ h u k v) :
    ∃ D : H →ₗ[R] K, (∀ x, D x ∈ I • (⊤ : Submodule R K)) ∧
      Nonempty (Contraction d₀ d₁ d₂ D) := by
  obtain ⟨D, hD, T, _⟩ := minimal_model_with_lifts hI z₁ z₂ B
  exact ⟨D, hD, ⟨T⟩⟩

end Cancellation

section Coefficients

variable (A : Type*) [CommRing A] [Algebra R A]

/-- Extension of scalars on a single linear map. -/
def extend (f : M →ₗ[R] N) : A ⊗[R] M →ₗ[A] A ⊗[R] N :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id f

@[simp] theorem extend_tmul (f : M →ₗ[R] N) (a : A) (x : M) :
    extend A f (a ⊗ₜ[R] x) = a ⊗ₜ[R] f x := rfl

private theorem extend_add (f g : M →ₗ[R] N) :
    extend A (f + g) = extend A f + extend A g :=
  TensorProduct.AlgebraTensorModule.map_add_right _ _ _

private theorem extend_zero : extend A (0 : M →ₗ[R] N) = 0 := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  simp

private theorem extend_id : extend A (LinearMap.id : M →ₗ[R] M) = LinearMap.id :=
  TensorProduct.AlgebraTensorModule.map_id

private theorem extend_comp (g : N →ₗ[R] K) (f : M →ₗ[R] N) :
    extend A (g ∘ₗ f) = extend A g ∘ₗ extend A f := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  rfl

/-- All chain and homotopy identities survive arbitrary scalar extension,
including nonflat quotients. -/
def Contraction.baseChange (T : Contraction d₀ d₁ d₂ D) :
    Contraction (extend A d₀) (extend A d₁) (extend A d₂) (extend A D) where
  i₁ := extend A T.i₁
  i₂ := extend A T.i₂
  p₁ := extend A T.p₁
  p₂ := extend A T.p₂
  s₁ := extend A T.s₁
  s₂ := extend A T.s₂
  s₃ := extend A T.s₃
  d₁d₀ := by rw [← extend_comp, T.d₁d₀, extend_zero]
  d₂d₁ := by rw [← extend_comp, T.d₂d₁, extend_zero]
  incl := by rw [← extend_comp, T.incl, extend_comp]
  incl_top := by rw [← extend_comp, T.incl_top, extend_zero]
  proj := by rw [← extend_comp, T.proj, extend_comp]
  proj_bot := by rw [← extend_comp, T.proj_bot, extend_zero]
  retract₁ := by rw [← extend_comp, T.retract₁, extend_id]
  retract₂ := by rw [← extend_comp, T.retract₂, extend_id]
  homotopy₀ := by rw [← extend_comp, T.homotopy₀, extend_id]
  homotopy₁ := by
    rw [← extend_comp, ← extend_comp, ← extend_comp, ← extend_add, ← extend_add,
      T.homotopy₁, extend_id]
  homotopy₂ := by
    rw [← extend_comp, ← extend_comp, ← extend_comp, ← extend_add, ← extend_add,
      T.homotopy₂, extend_id]
  homotopy₃ := by rw [← extend_comp, T.homotopy₃, extend_id]

/-- Minimality after any coefficient change taking I into J. -/
theorem extend_minimal {J : Ideal A} (hIJ : ∀ r ∈ I, algebraMap R A r ∈ J)
    (hD : ∀ x, D x ∈ I • (⊤ : Submodule R K)) (x : A ⊗[R] H) :
    extend A D x ∈ J • (⊤ : Submodule A (A ⊗[R] K)) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul a x =>
    rw [extend_tmul]
    refine Submodule.smul_induction_on (p := fun y =>
      a ⊗ₜ[R] y ∈ J • (⊤ : Submodule A (A ⊗[R] K))) (hD x) ?_ ?_
    · intro r hr y _
      rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul A r]
      exact Submodule.smul_mem_smul (hIJ r hr) Submodule.mem_top
    · intro y z hy hz
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hy hz

end Coefficients

/-- Cycles modulo those cycles which are boundaries. -/
abbrev Cohomology (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂) :=
  (LinearMap.ker g) ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype

namespace Contraction

variable (T : Contraction d₀ d₁ d₂ D)

/-- In degree one the projection maps cycles onto the kernel of the
minimal differential and kills precisely the original boundaries. -/
def first : Cohomology d₀ d₁ ≃ₗ[R] LinearMap.ker D := by
  let p : LinearMap.ker d₁ →ₗ[R] LinearMap.ker D :=
    (T.p₁.domRestrict (LinearMap.ker d₁)).codRestrict (LinearMap.ker D) (by
      intro x
      have hx : d₁ x.val = 0 := x.property
      have eq : T.p₂ (d₁ x.val) = D (T.p₁ x.val) := LinearMap.congr_fun T.proj x.val
      change D (T.p₁ x.val) = 0
      rw [← eq, hx, map_zero])
  have surj : Function.Surjective p := by
    intro x
    have hx : D x.val = 0 := x.property
    have ix : d₁ (T.i₁ x.val) = T.i₂ (D x.val) := LinearMap.congr_fun T.incl x.val
    refine ⟨⟨T.i₁ x.val, LinearMap.mem_ker.mpr (by rw [ix, hx, map_zero])⟩, ?_⟩
    exact Subtype.ext (LinearMap.congr_fun T.retract₁ x.val)
  have ker : (LinearMap.range d₀).comap (LinearMap.ker d₁).subtype = LinearMap.ker p := by
    ext x
    change x.val ∈ LinearMap.range d₀ ↔ p x = 0
    constructor
    · rintro ⟨y, hy⟩
      apply Subtype.ext
      change T.p₁ x.val = 0
      rw [← hy]
      exact LinearMap.congr_fun T.proj_bot y
    · intro hz
      have hx : T.p₁ x.val = 0 := congrArg Subtype.val hz
      have hc : d₁ x.val = 0 := x.property
      have he : T.i₁ (T.p₁ x.val) + d₀ (T.s₁ x.val) + T.s₂ (d₁ x.val) = x.val :=
        LinearMap.congr_fun T.homotopy₁ x.val
      exact ⟨T.s₁ x.val, by simpa [hx, hc] using he⟩
  exact (Submodule.quotEquivOfEq _ _ ker).trans (p.quotKerEquivOfSurjective surj)

/-- In degree two the quotient is the actual cokernel of D. -/
def second : Cohomology d₁ d₂ ≃ₗ[R] K ⧸ LinearMap.range D := by
  let q := (LinearMap.range D).mkQ
  let p := q ∘ₗ T.p₂.domRestrict (LinearMap.ker d₂)
  have surj : Function.Surjective p := by
    intro z
    obtain ⟨y, rfl⟩ := (LinearMap.range D).mkQ_surjective z
    have iy : d₂ (T.i₂ y) = 0 := LinearMap.congr_fun T.incl_top y
    refine ⟨⟨T.i₂ y, LinearMap.mem_ker.mpr iy⟩, ?_⟩
    exact congrArg q (LinearMap.congr_fun T.retract₂ y)
  have ker : (LinearMap.range d₁).comap (LinearMap.ker d₂).subtype = LinearMap.ker p := by
    ext y
    change y.val ∈ LinearMap.range d₁ ↔ Submodule.Quotient.mk (T.p₂ y.val) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨x, hx⟩
      rw [← hx]
      exact ⟨T.p₁ x, (LinearMap.congr_fun T.proj x).symm⟩
    · rintro ⟨x, hx⟩
      have hc : d₂ y.val = 0 := y.property
      have he : T.i₂ (T.p₂ y.val) + d₁ (T.s₂ y.val) + T.s₃ (d₂ y.val) = y.val :=
        LinearMap.congr_fun T.homotopy₂ y.val
      have hi : d₁ (T.i₁ x) = T.i₂ (D x) := LinearMap.congr_fun T.incl x
      refine ⟨T.i₁ x + T.s₂ y.val, ?_⟩
      rw [map_add, hi, hx]
      simpa [hc] using he
  exact (Submodule.quotEquivOfEq _ _ ker).trans (p.quotKerEquivOfSurjective surj)

end Contraction

section Matrix

variable {ι : Type*} [Fintype ι]

/-- The column-vector convention for the matrix of the two-term model. -/
def action (M : Matrix ι ι R) : (ι → R) →ₗ[R] (ι → R) where
  toFun := M.mulVec
  map_add' := M.mulVec_add
  map_smul' := M.mulVec_smul

variable [DecidableEq ι]

private theorem expand (x : ι → R) :
    ∑ j, x j • (Pi.single j 1 : ι → R) = x := by
  simp_rw [← Pi.single_smul', smul_eq_mul, mul_one]
  exact Finset.univ_sum_single x

/-- Square matrix version with the given residual basis in degree one. -/
theorem minimal_matrix
    [Module.Projective R C₁] [Module.Projective R C₂] [Module.Projective R C₃]
    {h : (ι → R) →ₗ[R] C₁} {u : U →ₗ[R] C₁}
    {k : (ι → R) →ₗ[R] C₂} {v : C₃ →ₗ[R] C₂}
    (hI : I ^ n = 0) (z₁ : d₁ ∘ₗ d₀ = 0) (z₂ : d₂ ∘ₗ d₁ = 0)
    (B : ResidualSplitting I d₀ d₁ d₂ h u k v) :
    ∃ M : Matrix ι ι R, M.map (Ideal.Quotient.mk I) = 0 ∧
      ∃ T : Contraction d₀ d₁ d₂ (action M),
        ∀ x, h x - T.i₁ x ∈ I • (⊤ : Submodule R C₁) := by
  obtain ⟨D, hD, T, hi, _⟩ := minimal_model_with_lifts hI z₁ z₂ B
  let M : Matrix ι ι R := Matrix.of fun i j => D (Pi.single j 1) i
  have rep : action M = D := by
    apply LinearMap.ext
    intro x
    funext i
    have he := congrArg (fun z => D z i) (expand x)
    simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at he
    change ∑ j, D (Pi.single j 1) i * x j = D x i
    simpa only [mul_comm] using he
  refine ⟨M, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hm := map_filtration (LinearMap.proj i : (ι → R) →ₗ[R] R) (hD (Pi.single j 1))
    change D (Pi.single j 1) i ∈ I * (⊤ : Ideal R) at hm
    rw [Ideal.mul_top] at hm
    exact hm
  · rw [rep]
    exact ⟨T, hi⟩

variable (A : Type*) [CommRing A] [Algebra R A]

private def evalVector : A ⊗[R] (ι → R) →ₗ[A] (ι → A) :=
  LinearMap.pi fun i => (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap ∘ₗ
    extend A (LinearMap.proj i : (ι → R) →ₗ[R] R)

omit [Fintype ι] [DecidableEq ι] in
private lemma evalVector_tmul (a : A) (x : ι → R) (i : ι) :
    evalVector A (a ⊗ₜ[R] x) i = x i • a :=
  TensorProduct.AlgebraTensorModule.rid_tmul A _ _

/-- Identify the specialized free module with column vectors over A. -/
def vectorEquiv : A ⊗[R] (ι → R) ≃ₗ[A] (ι → A) := by
  let g := Fintype.linearCombination A (fun j : ι =>
    (1 : A) ⊗ₜ[R] (Pi.single j 1 : ι → R))
  refine LinearEquiv.ofLinear (evalVector A) g ?_ ?_
  · apply LinearMap.ext
    intro x
    funext i
    change evalVector A (g x) i = x i
    simp [g, Fintype.linearCombination_apply, map_sum, Finset.sum_apply, evalVector_tmul,
      Pi.single_apply, apply_ite, ite_smul]
  · apply TensorProduct.AlgebraTensorModule.ext
    intro a x
    change g (evalVector A (a ⊗ₜ[R] x)) = a ⊗ₜ[R] x
    simp only [g, Fintype.linearCombination_apply, evalVector_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp_rw [TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, expand]

omit [DecidableEq ι] in
private lemma specialized_action (M : Matrix ι ι R) :
    evalVector A ∘ₗ extend A (action M) =
      action (M.map (algebraMap R A)) ∘ₗ evalVector A := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  funext i
  rw [LinearMap.comp_apply, extend_tmul, evalVector_tmul]
  change (∑ j, M i j * x j) • a = ∑ j, algebraMap R A (M i j) * evalVector A (a ⊗ₜ[R] x) j
  simp [evalVector_tmul, Algebra.smul_def, map_sum, Finset.sum_mul, mul_assoc]

/-- After arbitrary specialization, H² of the original complex is the
cokernel of the original matrix specialized entry by entry. -/
def Contraction.specializedCoker {M : Matrix ι ι R}
    (T : Contraction d₀ d₁ d₂ (action M)) :
    Cohomology (extend A d₁) (extend A d₂) ≃ₗ[A]
      (ι → A) ⧸ LinearMap.range (action (M.map (algebraMap R A))) := by
  refine (T.baseChange A).second.trans (Submodule.Quotient.equiv _ _ (vectorEquiv A) ?_)
  change Submodule.map (evalVector A) (LinearMap.range (extend A (action M))) = _
  rw [← LinearMap.range_comp, specialized_action]
  exact LinearMap.range_comp_of_range_eq_top (f := evalVector A) _
    (vectorEquiv (R := R) (ι := ι) A).range

end Matrix

end Selmer.Reduction

#print axioms Selmer.Reduction.lift_bijective
#print axioms Selmer.Reduction.minimal_model_with_lifts
#print axioms Selmer.Reduction.minimal_model
#print axioms Selmer.Reduction.Contraction.baseChange
#print axioms Selmer.Reduction.extend_minimal
#print axioms Selmer.Reduction.Contraction.first
#print axioms Selmer.Reduction.Contraction.second
#print axioms Selmer.Reduction.minimal_matrix
#print axioms Selmer.Reduction.Contraction.specializedCoker
