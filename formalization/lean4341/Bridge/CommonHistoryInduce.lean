import Bridge.CommonHistoryTransfer

/-!
# Conjugation-invariant tests for marked rational prime counts
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.FrobeniusAverage
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic


variable {G U L C : Type*} [Group G] [Group U] [Group L] [Group C]
    (H : Subgroup G) (ν : G →* U) (rep : U → G) (ρ : G →* L)
    (ψ : H →* C) (f : C → ℂ)
    (ker : ∀ g, g ∈ H ↔ ν g = 1)
    (sec : ∀ u, ν (rep u) = u)
    (onto : Function.Surjective ρ)
    (full : Function.Surjective ψ)
    (conj : ∀ x y : H, f (ψ (y⁻¹*x*y)) = f (ψ x))
    (inv : ∀ x y : H, ρ x.val = ρ y.val → f (ψ x) = f (ψ y))
    (sub : ρ.ker ≤ H)

include conj in
theorem extend_conj (x : G) (y : H) :
    extend H ψ f (y.val⁻¹*x*y.val) = extend H ψ f x := by
  by_cases hx : x ∈ H
  · let z : H := ⟨x,hx⟩
    change extend H ψ f (y⁻¹*z*y).val = extend H ψ f z.val
    rw [extend_val,extend_val,conj]
  · rw [extend_zero _ _ _ hx]
    apply extend_zero
    rwa [H.mul_mem_cancel_right y.property,H.mul_mem_cancel_left (H.inv_mem y.property)]

include ker conj in
theorem extend_coset {y z : G} (h : ν y = ν z) (x : G) :
    extend H ψ f (y⁻¹*x*y) = extend H ψ f (z⁻¹*x*z) := by
  let r : H := ⟨z⁻¹*y,(ker _).mpr (by rw [map_mul,h,map_inv,inv_mul_cancel])⟩
  have e := extend_conj H ψ f conj (z⁻¹*x*z) r
  rw [← e]
  congr 1
  change _ = (z⁻¹*y)⁻¹*(z⁻¹*x*z)*(z⁻¹*y)
  group

include sub inv in
theorem factors {x y : G} (h : ρ x = ρ y) :
    extend H ψ f x = extend H ψ f y := by
  have hm : x⁻¹*y ∈ H := sub (show x⁻¹*y ∈ ρ.ker by
    rw [MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel])
  by_cases hx : x ∈ H
  · have hy : y ∈ H := (H.mul_mem_cancel_left (H.inv_mem hx)).mp hm
    simpa [extend,hx,hy] using inv ⟨x,hx⟩ ⟨y,hy⟩ h
  · have hy : y ∉ H := fun hy => hx (H.inv_mem_iff.mp ((H.mul_mem_cancel_right hy).mp hm))
    rw [extend_zero _ _ _ hx,extend_zero _ _ _ hy]

variable [Fintype U]

def marked (x : G) : ℂ :=
  ∑ u : U, extend H ψ f ((rep u)⁻¹*x*rep u)

include ker sec conj in
theorem marked_conj (x y : G) :
    marked H rep ψ f (y⁻¹*x*y) = marked H rep ψ f x := by
  apply Fintype.sum_equiv (Equiv.mulLeft (ν y))
  intro u
  have hu : ν (y * rep u) = ν (rep (Equiv.mulLeft (ν y) u)) := by
    rw [map_mul,sec,sec]
    rfl
  simpa only [mul_inv_rev,mul_assoc] using extend_coset H ν ψ f ker conj hu x

variable [Fintype L] [Fintype C]
include ker sec onto full sub conj inv in
/-- Induction from H followed by descent to the absolute quotient L.
No containment between the marked quotient C and L is needed. -/
theorem induce (bound : ∀ x, ‖f x‖ ≤ 1) :
    ∃ F : L → ℂ, (∀ x y, F (y⁻¹*x*y) = F x) ∧
      (∀ x, ‖F x‖ ≤ Nat.card U) ∧ mean F = mean f ∧
      ∀ g, F (ρ g) = marked H rep ψ f g := by
  choose sectionL liftL using (show Function.Surjective ρ from onto)
  let w : L → ℂ := fun x => extend H ψ f (sectionL x)
  have eq (g : G) : w (ρ g) = extend H ψ f g := factors H ρ ψ f inv sub (liftL _)
  let F (x : L) : ℂ := ∑ u : U, w ((ρ (rep u))⁻¹ * x * ρ (rep u))
  have agree (g : G) : F (ρ g) = marked H rep ψ f g := by
    simp only [F,marked,← map_inv,← map_mul,eq]
  refine ⟨F,?_,?_,?_,agree⟩
  · intro x y
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    rw [← map_inv,← map_mul,← map_mul,agree,agree,marked_conj H ν rep ψ f ker sec conj]
  · intro x
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : U, (1:ℝ) := by
        refine sum_le_sum fun u _ => ?_
        dsimp only [w,extend]
        split
        · apply bound
        · simp
      _ = _ := by simp [Nat.card_eq_fintype_card]
  · have ht (u : U) :
        ∑ x : L, w ((ρ (rep u))⁻¹*x*ρ (rep u)) = ∑ x : L, w x := by
      apply Fintype.sum_equiv (MulAut.conj (ρ (rep u))⁻¹).toEquiv
      intro x
      simp
    have h : mean F = (Nat.card U:ℂ) * mean w := by
      unfold mean F
      rw [sum_comm]
      simp_rw [ht]
      rw [sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card (α := U),mul_div_assoc]
    exact h.trans (transfer H ν rep ρ ψ f ker sec onto full w eq)

#print axioms induce

end ECPoints.Conductor.HaarFinite.FrobeniusAverage
