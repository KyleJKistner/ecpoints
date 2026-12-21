import Selmer.Reduction
import Selmer.Duality

/-!
# Degree-one cohomology after quotient specialization

A termwise quotient of a complex inherits the contraction identities in degree
one. We descend the maps before restricting to cycles, so even a specialized
cycle with no closed lift is covered. The comparison needs no flatness and
does not require a quotient description in degree three.
-/

set_option autoImplicit false
noncomputable section

namespace Selmer.QuotientKernel

variable {B S : Type*} [CommRing B] [CommRing S] {φ : B →+* S}

section Descent

variable {X Y U V : Type*} [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module S Y]
  [AddCommGroup U] [Module B U] [AddCommGroup V] [Module S V]

/-- A coefficient quotient of a module, described on elements. -/
structure IsQuotient (φ : B →+* S) (q : X →+ Y) : Prop where
  surj : Function.Surjective q
  smul : ∀ a x, q (a • x) = φ a • q x
  kernel : ∀ x, q x = 0 ↔ x ∈ RingHom.ker φ • (⊤ : Submodule B X)

variable {q : X →+ Y} {r : U →+ V}

private lemma lift_eq (hq : IsQuotient φ q) (hr : IsQuotient φ r)
    (f : X →ₗ[B] U) (x : X) :
    r (f (Function.surjInv hq.surj (q x))) = r (f x) := by
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub, hr.kernel]
  apply Reduction.map_filtration
  rw [← hq.kernel, map_sub, Function.surjInv_eq hq.surj, sub_self]

/-- Descend a linear map by lifting an arbitrary representative. Surjectivity
of the coefficient homomorphism gives linearity over the whole target ring. -/
def descend (hφ : Function.Surjective φ) (hq : IsQuotient φ q) (hr : IsQuotient φ r)
    (f : X →ₗ[B] U) : Y →ₗ[S] V where
  toFun y := r (f (Function.surjInv hq.surj y))
  map_add' y z := by
    obtain ⟨u, rfl⟩ := hq.surj y
    obtain ⟨v, rfl⟩ := hq.surj z
    rw [← map_add, lift_eq hq hr, lift_eq hq hr, lift_eq hq hr, map_add, map_add]
  map_smul' s y := by
    obtain ⟨a, rfl⟩ := hφ s
    obtain ⟨x, rfl⟩ := hq.surj y
    rw [← hq.smul, lift_eq hq hr, lift_eq hq hr, map_smul, hr.smul]
    rfl

theorem descend_apply (hφ : Function.Surjective φ) (hq : IsQuotient φ q)
    (hr : IsQuotient φ r) (f : X →ₗ[B] U) (x : X) :
    descend hφ hq hr f (q x) = r (f x) := lift_eq hq hr f x

end Descent

variable {ι : Type*} [Fintype ι]

/-- A finite column specializes coordinate by coordinate. -/
theorem vector (hφ : Function.Surjective φ) :
    IsQuotient φ (Normalize.mapVector (ι := ι) φ).toAddMonoidHom where
  surj y := by
    choose x hx using fun i => hφ (y i)
    exact ⟨x, funext hx⟩
  smul := (Normalize.mapVector φ).map_smulₛₗ
  kernel x := by
    classical
    constructor
    · intro h
      rw [← Finset.univ_sum_single x]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hi : x i ∈ RingHom.ker φ := congrFun h i
      have hx : Pi.single i (x i) = x i • (Pi.single i 1 : ι → B) := by
        rw [← Pi.single_smul', smul_eq_mul, mul_one]
      rw [hx]
      exact Submodule.smul_mem_smul hi Submodule.mem_top
    · intro h
      funext i
      have hi := Reduction.map_filtration (LinearMap.proj i : (ι → B) →ₗ[B] B) h
      change x i ∈ RingHom.ker φ * (⊤ : Ideal B) at hi
      rw [Ideal.mul_top] at hi
      exact hi

variable {C₀ C₁ C₂ C₃ D₀ D₁ D₂ : Type*}
  [AddCommGroup C₀] [Module B C₀] [AddCommGroup C₁] [Module B C₁]
  [AddCommGroup C₂] [Module B C₂] [AddCommGroup C₃] [Module B C₃]
  [AddCommGroup D₀] [Module S D₀] [AddCommGroup D₁] [Module S D₁]
  [AddCommGroup D₂] [Module S D₂]

/-- Termwise specialization and the two commuting squares around degree one. -/
structure Data (φ : B →+* S) (d₀ : C₀ →ₗ[B] C₁) (d₁ : C₁ →ₗ[B] C₂)
    (δ₀ : D₀ →ₗ[S] D₁) (δ₁ : D₁ →ₗ[S] D₂)
    (q₀ : C₀ →+ D₀) (q₁ : C₁ →+ D₁) (q₂ : C₂ →+ D₂) : Prop where
  surj : Function.Surjective φ
  deg₀ : IsQuotient φ q₀
  deg₁ : IsQuotient φ q₁
  deg₂ : IsQuotient φ q₂
  comm₀ : ∀ x, q₁ (d₀ x) = δ₀ (q₀ x)
  comm₁ : ∀ x, q₂ (d₁ x) = δ₁ (q₁ x)

variable {d₀ : C₀ →ₗ[B] C₁} {d₁ : C₁ →ₗ[B] C₂} {d₂ : C₂ →ₗ[B] C₃}
  {δ₀ : D₀ →ₗ[S] D₁} {δ₁ : D₁ →ₗ[S] D₂}
  {q₀ : C₀ →+ D₀} {q₁ : C₁ →+ D₁} {q₂ : C₂ →+ D₂} {M : Matrix ι ι B}
  (T : Reduction.Contraction d₀ d₁ d₂ (Reduction.action M))
  (h : Data φ d₀ d₁ δ₀ δ₁ q₀ q₁ q₂)

include T h in
theorem complex : δ₁ ∘ₗ δ₀ = 0 := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := h.deg₀.surj y
  have hz : d₁ (d₀ x) = 0 := LinearMap.congr_fun T.d₁d₀ x
  rw [LinearMap.comp_apply, ← h.comm₀, ← h.comm₁, hz, map_zero]
  rfl

include h in
/-- Any lift of a specialized kernel vector gives a specialized cocycle. -/
theorem incl_cycle (x : ι → B) (hx : Normalize.differential (M.map φ) (φ ∘ x) = 0) :
    δ₁ (q₁ (T.i₁ x)) = 0 := by
  have e : d₁ (T.i₁ x) = T.i₂ (Reduction.action M x) := LinearMap.congr_fun T.incl x
  have hz : (Normalize.mapVector φ).toAddMonoidHom (Reduction.action M x) = 0 :=
    (funext (φ.map_mulVec M x)).trans hx
  rw [← h.comm₁, e, ← descend_apply h.surj (vector h.surj) h.deg₂ T.i₂, hz, map_zero]

/-- The projection of the contraction induces an isomorphism from the actual
specialized cohomology to the kernel of the entrywise specialized matrix. -/
def equiv : Reduction.Cohomology δ₀ δ₁ ≃ₗ[S] Duality.Kernel (M.map φ) := by
  let qv := (Normalize.mapVector (ι := ι) φ).toAddMonoidHom
  have v : IsQuotient φ qv := vector h.surj
  let P := descend h.surj h.deg₁ v T.p₁
  let I := descend h.surj v h.deg₁ T.i₁
  have hp (x : C₁) : P (q₁ x) = qv (T.p₁ x) := descend_apply _ _ _ _ _
  have hi (x : ι → B) : I (qv x) = q₁ (T.i₁ x) := descend_apply _ _ _ _ _
  have mult (x : ι → B) :
      qv (Reduction.action M x) = Normalize.differential (M.map φ) (qv x) :=
    funext (φ.map_mulVec M x)
  have proj (y : D₁) (hy : δ₁ y = 0) : Normalize.differential (M.map φ) (P y) = 0 := by
    obtain ⟨x, rfl⟩ := h.deg₁.surj y
    rw [← h.comm₁] at hy
    have e : T.p₂ (d₁ x) = Reduction.action M (T.p₁ x) := LinearMap.congr_fun T.proj x
    rw [hp, ← mult, ← e, ← descend_apply h.surj h.deg₂ v T.p₂, hy, map_zero]
  have incl (y : ι → S) (hy : Normalize.differential (M.map φ) y = 0) : δ₁ (I y) = 0 := by
    obtain ⟨x, rfl⟩ := v.surj y
    rw [hi]
    exact incl_cycle T h x hy
  let p : LinearMap.ker δ₁ →ₗ[S] Duality.Kernel (M.map φ) :=
    (P.domRestrict (LinearMap.ker δ₁)).codRestrict _ (fun x => proj x.val x.property)
  have onto : Function.Surjective p := by
    intro y
    refine ⟨⟨I y.val, incl _ y.property⟩, Subtype.ext ?_⟩
    change P (I y.val) = y.val
    obtain ⟨x, hx⟩ := v.surj y.val
    have e : T.p₁ (T.i₁ x) = x := LinearMap.congr_fun T.retract₁ x
    rw [← hx, hi, hp, e]
  have ker : (LinearMap.range δ₀).comap (LinearMap.ker δ₁).subtype = LinearMap.ker p := by
    ext y
    change y.val ∈ LinearMap.range δ₀ ↔ p y = 0
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨x, rfl⟩ := h.deg₀.surj z
      apply Subtype.ext
      change P y.val = 0
      have e : T.p₁ (d₀ x) = 0 := LinearMap.congr_fun T.proj_bot x
      rw [← hz, ← h.comm₀, hp, e, map_zero]
    · intro hy
      have hz : P y.val = 0 := congrArg Subtype.val hy
      have hc : δ₁ y.val = 0 := y.property
      obtain ⟨x, hx⟩ := h.deg₁.surj y.val
      have e : T.i₁ (T.p₁ x) + d₀ (T.s₁ x) + T.s₂ (d₁ x) = x :=
        LinearMap.congr_fun T.homotopy₁ x
      have eq := congrArg q₁ e
      rw [map_add, map_add, ← hi, ← hp, h.comm₀,
        ← descend_apply h.surj h.deg₂ h.deg₁ T.s₂, h.comm₁, hx, hz, hc,
        map_zero, map_zero, zero_add, add_zero] at eq
      exact ⟨q₀ (T.s₁ x), eq⟩
  exact (Submodule.quotEquivOfEq _ _ ker).trans (p.quotKerEquivOfSurjective onto)

/-- To evaluate the comparison, lift a cycle as a cochain and project its
lift. The lift need not be a cycle. -/
theorem equiv_apply (x : C₁) (hx : δ₁ (q₁ x) = 0) :
    (equiv T h (Submodule.Quotient.mk (⟨q₁ x, hx⟩ : LinearMap.ker δ₁))).val =
      φ ∘ T.p₁ x :=
  descend_apply h.surj h.deg₁ (vector h.surj) T.p₁ x

/-- The inverse is represented by the inclusion of any lift of a kernel vector. -/
theorem equiv_symm_apply (x : ι → B) (hx : Normalize.differential (M.map φ) (φ ∘ x) = 0) :
    (equiv T h).symm ⟨φ ∘ x, hx⟩ =
      Submodule.Quotient.mk (⟨q₁ (T.i₁ x), incl_cycle T h x hx⟩ : LinearMap.ker δ₁) := by
  apply (equiv T h).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  have e : T.p₁ (T.i₁ x) = x := LinearMap.congr_fun T.retract₁ x
  rw [equiv_apply, e]

end Selmer.QuotientKernel

#print axioms Selmer.QuotientKernel.descend
#print axioms Selmer.QuotientKernel.vector
#print axioms Selmer.QuotientKernel.complex
#print axioms Selmer.QuotientKernel.equiv
#print axioms Selmer.QuotientKernel.equiv_apply
#print axioms Selmer.QuotientKernel.equiv_symm_apply
