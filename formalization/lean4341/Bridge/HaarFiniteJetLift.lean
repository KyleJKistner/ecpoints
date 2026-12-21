import Bridge.HaarFiniteJetKernel
import Selmer.Primitive

/-!
# Lifting joint values to the coefficient module

The residual relation is tested on the absolute group. Its simultaneous
kernel maps to the recorded group by restriction. Conjugation by the old
scalar actions supplies the stability needed for nilpotent lifting.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open Selmer Frobenius Translation Coprime

variable {K G H Γ ι R W : Type*} [Field K] [Group G] [CommGroup H] [Group Γ]
  [CommRing R] [StarRing R] [AddCommGroup W] [Module R W]
  (A : G →* Module.End K (K × K)) (χ : G →* H)
  (π : G →* Γ) {f : Form R W} (c : Frobenius.Cochain f Γ ι)
  (trivial : ∀ u : jointKernel A χ, c.L (π u.val) = 1)
  {e z : W} (unitPair : f.pair e z = 1)

include trivial unitPair in
theorem jointKernel_sim (u : jointKernel A χ) : c.χ (π u.val) = 1 := by
  have h := c.sim (π u.val) e z
  rw [trivial u, Module.End.one_apply, Module.End.one_apply, unitPair, mul_one] at h
  exact h.symm

variable [Fintype ι]
  (S : Set R) (generate : Subring.closure S = ⊤)
  (scalars : ∀ r ∈ S, ∃ g : G, ∀ w, c.L (π g) w = r • w)
  {I : Ideal R} {n : ℕ} (nil : I ^ n = ⊥)
  (ρ : W →+ K × K) (ker : ∀ x, ρ x = 0 → x ∈ I • (⊤ : Submodule R W))

include trivial unitPair generate scalars nil ker in
theorem lift_joint_kernel
    (res : Function.Surjective (fun u : jointKernel A χ => fun i => ρ (c.x (π u.val) i))) :
    Function.Surjective (fun u : jointKernel A χ => c.x (π u.val)) := by
  let D := Primitive.inflate c π
  let b := D.restrict (jointKernel A χ).subtype trivial
    (jointKernel_sim A χ π c trivial unitPair)
  have move : ∀ r ∈ S, ∀ u, ∃ v, b.x v = r • b.x u := by
    intro r hr
    obtain ⟨g, hg⟩ := scalars r hr
    exact scalar_action A.toHomUnits χ D trivial r g hg
  apply b.lift_joint (scalar_stable b S generate move) (n := n) (I := I)
    (nil.trans Ideal.zero_eq_bot.symm)
  intro y
  obtain ⟨u, hu⟩ := res (fun i => ρ (y i))
  refine ⟨u, tuple_error _ fun i => ker _ ?_⟩
  rw [Pi.sub_apply, map_sub, sub_eq_zero]
  exact (congrFun hu i).symm

variable (reduce : ∀ g x, ρ (c.L (π g) x) = A g (ρ x))
  (prime : ∀ a : K, ∃ m : ℕ, (m : K) = a)
  (indep : ∀ a : ι → K, (∃ w, ∀ g, combine a (fun v i => ρ (c.x (π v) i)) g =
    A g w - w) → a = 0)

include reduce in
omit [Fintype ι] in
theorem residual_cocycle (g h : G) (i : ι) :
    ρ (c.x (π (g * h)) i) = ρ (c.x (π g) i) + A g (ρ (c.x (π h) i)) := by
  rw [map_mul, c.x_mul, map_add, reduce]

include trivial unitPair generate scalars nil ker reduce prime indep in
theorem joint_kernel_image (s : G) (minus : ∀ v, A s v = -v)
    {t : K} (half : t + t = 1) (simple : SimplePlane A) (split : SplitInvolution A) :
    Function.Surjective (fun u : jointKernel A χ => c.x (π u.val)) :=
  lift_joint_kernel A χ π c trivial unitPair S generate scalars nil ρ ker
    (joint_values_split A χ _ (residual_cocycle A π c ρ reduce) prime indep
      s minus half simple split)

include trivial unitPair generate scalars nil ker reduce prime indep in
theorem joint_kernel_image_shears (g h : G)
    (up : ∀ v, A g v = (v.1 + v.2, v.2)) (lo : ∀ v, A h v = (v.1, v.2 + v.1))
    {t : K} (half : t + t = 1) :
    Function.Surjective (fun u : jointKernel A χ => c.x (π u.val)) :=
  lift_joint_kernel A χ π c trivial unitPair S generate scalars nil ρ ker
    (joint_values_shears A χ _ (residual_cocycle A π c ρ reduce) prime indep g h up lo half)

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.jointKernel_sim
#print axioms ECPoints.Conductor.HaarFinite.lift_joint_kernel
#print axioms ECPoints.Conductor.HaarFinite.joint_kernel_image
#print axioms ECPoints.Conductor.HaarFinite.joint_kernel_image_shears
