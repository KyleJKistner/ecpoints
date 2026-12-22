import Bridge.CommonHistoryStable

/-!
# A transfer identity for finite averages on different quotients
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

def extend (g : G) : ℂ :=
  if h : g ∈ H then f (ψ ⟨g,h⟩) else 0

theorem extend_val (g : H) :
    extend H ψ f g.val = f (ψ g) := by simp [extend, g.property]

theorem extend_zero {g : G} (h : g ∉ H) :
    extend H ψ f g = 0 := by simp [extend,h]

variable [Fintype U] [Fintype L] [Fintype C]

include ker sec in
theorem sum_grid
    (t : C → H) (ht : ∀ c, ψ (t c) = c) (g : G) :
    ∑ u : U, ∑ c : C, extend H ψ f (g * (rep u * (t c).val)) =
      ∑ c : C, f c := by
  rw [Finset.sum_eq_single (ν g)⁻¹]
  · let a : H := ⟨g * rep (ν g)⁻¹, (ker _).mpr (by rw [map_mul,sec,mul_inv_cancel])⟩
    apply Fintype.sum_equiv (Equiv.mulLeft (ψ a))
    intro c
    rw [← mul_assoc]
    change extend H ψ f (a * t c).val = f (ψ a * c)
    rw [extend_val,map_mul,ht]
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro c _
    apply extend_zero
    rw [ker,map_mul,map_mul,(ker _).mp (t c).property,mul_one,sec]
    exact fun h => hu (inv_eq_iff_mul_eq_one.mpr h).symm
  · simp

theorem sum_reindex (k : L) (F : L → ℂ) :
    ∑ l : L, F (l*k) = ∑ l : L, F l :=
  Fintype.sum_equiv (Equiv.mulRight k) _ _ (fun _ => rfl)

include ker sec onto full in
/-- The target observable can use a quotient Γ that is incomparable
with L. The sole restriction is that the extended test factors through L. -/
theorem transfer (F : L → ℂ)
    (agree : ∀ g, F (ρ g) = extend H ψ f g) :
    (Nat.card U:ℂ) * mean F = mean f := by
  choose t ht using full
  let v (u : U) (c : C) := ρ (rep u * (t c).val)
  have row (l : L) : (∑ u, ∑ c, F (l * v u c)) = ∑ c, f c := by
    obtain ⟨g,rfl⟩ := onto l
    simp only [v,← map_mul,agree]
    exact sum_grid H ν rep ψ f ker sec t ht g
  have eq : (Nat.card L:ℂ) * ∑ c, f c =
      (Nat.card U : ℂ) * ((Nat.card C:ℂ) * ∑ l, F l) := by
    calc
      _ = (∑ _ : L, ∑ c, f c) := by
        rw [sum_const,card_univ,Nat.card_eq_fintype_card,nsmul_eq_mul]
      _ = (∑ l, ∑ u, ∑ c, F (l * v u c)) := (Finset.sum_congr rfl fun l _ => row l).symm
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (univ : Finset L)) (t := (univ : Finset C))]
        simp only [sum_reindex,sum_const,card_univ,Nat.card_eq_fintype_card,nsmul_eq_mul]
  have hl : (Nat.card L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hc : (Nat.card C:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  unfold mean
  field_simp
  linear_combination -eq

#print axioms transfer

end ECPoints.Conductor.HaarFinite.FrobeniusAverage
