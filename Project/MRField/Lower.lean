import MRField.Truncate

/-!
# The lower count by appending a large prime

Only the Chebyshev lower bound above the square root is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Euler
open Finset Real
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {X : ℝ}

variable {A H Z R M c : ℝ}
namespace Upper
variable (u : Upper q w D A)
include u

theorem omit_small {t : Finset V} (ht : t ⊆ below q D Z) (hz : 0 < Z) (y : ℝ) :
    theta q w D y - A * Z ≤ theta q w (D \ t) y := by
  have sub : below q D y ∩ t ⊆ below q D y := inter_subset_left
  have eq : below q (D \ t) y = below q D y \ (below q D y ∩ t) := by
    ext i
    simp only [mem_sdiff,mem_inter,mem_below]
    tauto
  have le : ∑ v ∈ below q D y ∩ t, w v * log (q v) ≤ theta q w D Z :=
    sum_le_sum_of_subset_of_nonneg (inter_subset_right.trans ht)
      (fun _ hv _ => atom_nonneg u.one (u.nonneg _ (mem_below.mp hv).1))
  rw [theta,theta,eq,sum_sdiff_eq_sub sub]
  exact sub_le_sub_left (le.trans (u.bound Z hz)) _

theorem append (hz : 0 < Z) (hh : 1 < H) (hc : 0 < c) (hR : H * H = X)
    (hsep : A * Z ≤ c / 2 * H)
    (lower : ∀ y : ℝ, H ≤ y → y ≤ X → c * y ≤ theta q w D y) :
    (c / 2 * X) * (∑ t ∈ window q (below q D Z) H, val w t / val q t) ≤ score q w D X := by
  have hs : window q (below q D Z) H ⊆ D.powerset :=
    fun t ht => mem_powerset.mpr ((mem_window.mp ht).1.trans (filter_subset _ _))
  rw [double u.one,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · apply sum_le_sum
    intro t ht
    obtain ⟨hsub,hsize⟩ := mem_window.mp ht
    have hv := val_pos u.one t
    have hH := zero_lt_one.trans hh
    have hX : 0 < X := hR ▸ mul_pos hH hH
    have h₁ : H ≤ X / val q t := (le_div_iff₀ hv).mpr
      ((mul_le_mul_of_nonneg_left hsize hH.le).trans_eq hR)
    have h₂ := div_le_self hX.le (val_one u.one t)
    have h₃ := (lower _ h₁ h₂).trans (sub_le_iff_le_add.mp (u.omit_small hsub hz _))
    have ht' : c / 2 * (X / val q t) ≤ theta q w (D \ t) (X / val q t) := by
      linarith [hsep.trans (mul_le_mul_of_nonneg_left h₁ (half_pos hc).le)]
    have hw := val_nonneg (fun v hv => u.nonneg v (mem_below.mp (hsub hv)).1)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ht' hw)
  intro t ht _
  exact mul_nonneg (val_nonneg fun v hv => u.nonneg _ (mem_powerset.mp ht hv))
    (theta_nonneg u.one (u.sub (show D \ t ⊆ D from sdiff_subset)).nonneg _)

theorem lower (hz : 2 ≤ Z) (hh : 1 < H) (hc : 0 < c) (hR : H * H = X)
    (hsep : A * Z ≤ c / 2 * H) (hr : 2 ≤ R) (hD : ∀ v ∈ D, q v ≤ R)
    (htr : 2 * slope A * log Z ≤ log H) (hcost : slope A * log R ≤ M * log Z)
    (lower : ∀ y : ℝ, H ≤ y → y ≤ X → c * y ≤ theta q w D y) :
    c * X * harmonic q w D ≤ 4 * exp M * (mass q w D X * log X) := by
  have hz' : 0 < Z := by linarith
  have hH := zero_lt_one.trans hh
  have hX : 0 < X := hR ▸ mul_pos hH hH
  have hp := u.tail_estimate (one_lt_two.trans_le hz) hr hD hcost
  have ht := (u.sub (show below q D Z ⊆ D from filter_subset _ _)).truncation hz
    (fun v hv => (mem_below.mp hv).2) hh htr
  have ha := (u.append hz' hh hc hR hsep lower).trans u.score_log
  calc
    _ ≤ c * X * (exp M * (2 * ∑ t ∈ window q (below q D Z) H, val w t / val q t)) :=
      mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left ht (exp_pos M).le))
        (mul_pos hc hX).le
    _ = (4 * exp M) * ((c / 2 * X) * ∑ t ∈ window q (below q D Z) H,
        val w t / val q t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

end Upper
end MRField.Euler
#print axioms MRField.Euler.Upper.lower
