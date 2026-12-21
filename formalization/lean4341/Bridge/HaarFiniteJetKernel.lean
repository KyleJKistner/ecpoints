import Selmer.Coprime

/-!
# Joint tuple values on the old kernel in residual characteristic

The action group may have order divisible by the residue characteristic.
A lift of minus the identity is central modulo the joint kernel of the
residual action and any abelian observations. The central-element lemma
therefore gives independence after restriction to that kernel.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 6400
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open Selmer Selmer.Translation Selmer.Coprime

variable {K G H ι : Type*} [Field K] [Group G] [CommGroup H]
  (A : G →* Module.End K (K × K)) (χ : G →* H)

/-- The observations can record all earlier additive characters. -/
abbrev jointKernel : Subgroup G := (A.toHomUnits.prod χ).ker

theorem jointKernel_action (u : jointKernel A χ) (v : K × K) : A u.val v = v := by
  have h : A.toHomUnits u.val = 1 := congrArg Prod.fst (MonoidHom.mem_ker.mp u.property)
  have e : A u.val = 1 := congrArg Units.val h
  rw [e, Module.End.one_apply]

theorem jointKernel_observation (u : jointKernel A χ) : χ u.val = 1 :=
  congrArg Prod.snd (MonoidHom.mem_ker.mp u.property)

theorem jointKernel_central (s : G) (minus : ∀ v, A s v = -v) (g : G) :
    ∃ u : jointKernel A χ, s * g = u.val * (g * s) := by
  have h : A.toHomUnits (s * g) = A.toHomUnits (g * s) := by
    apply Units.ext
    change A (s * g) = A (g * s)
    apply LinearMap.ext
    intro v
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      minus, minus, map_neg]
  refine ⟨⟨s * g * (g * s)⁻¹, ?_⟩, (inv_mul_cancel_right _ _).symm⟩
  rw [MonoidHom.mem_ker]
  apply Prod.ext
  · change A.toHomUnits (s * g * (g * s)⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  · change χ (s * g * (g * s)⁻¹) = 1
    rw [map_mul, map_inv, map_mul, map_mul, mul_comm (χ s), mul_inv_cancel]

variable [Fintype ι] (X : G → ι → K × K)
  (cocycle : ∀ g h i, X (g * h) i = X g i + A g (X h i))
  (prime : ∀ a : K, ∃ n : ℕ, (n : K) = a)
  (indep : ∀ a : ι → K, (∃ w, ∀ g, combine a X g = A g w - w) → a = 0)

include cocycle indep in
theorem joint_values_central (s : G) (minus : ∀ v, A s v = -v)
    {t : K} (half : t + t = 1)
    (plane : ∀ V : Submodule K (ι → K × K),
      (∀ g, ∀ v ∈ V, (fun i => A g (v i)) ∈ V) →
      (∀ a : ι → K, (∀ v ∈ V, ∑ i, a i • v i = 0) → a = 0) → V = ⊤)
    (fieldPrime : ∀ a : K, ∃ n : ℕ, (n : K) = a) :
    Function.Surjective (fun u : jointKernel A χ => X u.val) := by
  have hadd (u v : jointKernel A χ) : X (u * v).val = X u.val + X v.val := by
    funext i
    rw [Subgroup.coe_mul, cocycle, jointKernel_action A χ u, Pi.add_apply]
  let V := additiveImage fieldPrime (fun u : jointKernel A χ => X u.val) hadd
  have top : V = ⊤ := by
    apply plane
    · intro g v hv
      obtain ⟨u, rfl⟩ := (show ∃ u : jointKernel A χ, X u.val = v from hv)
      exact conj_kernel (A.toHomUnits.prod χ) (fun g => A g) X cocycle
        (jointKernel_action A χ) u g
    · intro a ha
      exact restrict_independent (jointKernel A χ).subtype (fun g => A g) X cocycle
        (jointKernel_action A χ) s (jointKernel_central A χ s minus) minus half indep a
        (fun u => ha _ (show X u.val ∈ V from ⟨u, rfl⟩))
  intro v
  change v ∈ V
  rw [top]
  exact Submodule.mem_top

include cocycle prime indep in
theorem joint_values_split (s : G) (minus : ∀ v, A s v = -v)
    {t : K} (half : t + t = 1) (simple : SimplePlane A) (split : SplitInvolution A) :
    Function.Surjective (fun u : jointKernel A χ => X u.val) :=
  joint_values_central A χ X cocycle indep s minus half (full A simple split half) prime

/-- Two elementary shears yield a lift of minus the identity. -/
theorem minus_of_shears (g h : G)
    (up : ∀ v, A g v = (v.1 + v.2, v.2)) (lo : ∀ v, A h v = (v.1, v.2 + v.1)) :
    ∀ v, A ((g * h⁻¹ * g) ^ 2) v = -v := by
  have inverse (v : K × K) : A h⁻¹ v = (v.1, v.2 - v.1) := by
    have he : A h (A h⁻¹ v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [lo] at he
    have hf := congrArg Prod.fst he
    have hs := congrArg Prod.snd he
    simp only at hf hs
    exact Prod.ext hf (eq_sub_iff_add_eq.mpr (by rw [← hf]; exact hs))
  have rotate (v : K × K) : A (g * h⁻¹ * g) v = (v.2, -v.1) := by
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, up, inverse, up]
    apply Prod.ext <;> simp only <;> abel
  intro v
  rw [pow_two, map_mul, Module.End.mul_apply, rotate, rotate]
  rfl

include cocycle prime indep in
theorem joint_values_shears (g h : G)
    (up : ∀ v, A g v = (v.1 + v.2, v.2)) (lo : ∀ v, A h v = (v.1, v.2 + v.1))
    {t : K} (half : t + t = 1) :
    Function.Surjective (fun u : jointKernel A χ => X u.val) := by
  refine joint_values_central A χ X cocycle indep _ (minus_of_shears A g h up lo) half ?_ prime
  intro V stable noRelation
  refine residual_full V ?_ ?_ noRelation
  · intro v hv
    have hv' := stable g v hv
    simp only [up] at hv'
    exact hv'
  · intro v hv
    have hv' := stable h v hv
    simp only [lo] at hv'
    exact hv'

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.jointKernel_central
#print axioms ECPoints.Conductor.HaarFinite.joint_values_central
#print axioms ECPoints.Conductor.HaarFinite.joint_values_split
#print axioms ECPoints.Conductor.HaarFinite.minus_of_shears
#print axioms ECPoints.Conductor.HaarFinite.joint_values_shears
