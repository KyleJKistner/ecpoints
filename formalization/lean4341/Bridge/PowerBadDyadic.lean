import Bridge.PowerBadWild
import Bridge.ConductorBadFields

/-!
# A common exceptional-field family for sampling and exposure

Every cumulative family from the original Selmer library gives a
dyadic family for the conductor estimates. Thresholds at least one
ignore records with discriminant zero, even for abstract data.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6000

namespace ECPoints.Exclusion
open Selmer.Support
open scoped Classical
variable {U : Type*} {good : ℕ → Prop} (F : BadFields U good)

open ECPoints.Conductor Filter Topology

def dyadic : DyadicBadFamily (Index F) where
  disc u := F.disc u.val
  rad u := rad (F.support u.val)
  D_star := F.D
  C_disc := F.B
  C_bad := F.K * allowance F
  eps := 0
  delta := 1 / (12 * (F.D : ℝ))
  hD_pos := by exact_mod_cast F.degree_pos
  hC_disc_pos := by exact_mod_cast F.const_pos
  hC_bad_nn := mul_nonneg (by exact_mod_cast F.count_nonneg) (zero_le_one.trans (allowance_ge F))
  heps := by have := F.degree_pos; positivity
  hdelta := le_rfl
  hrad_sqfree u := rad_sqfree (F.primes u.val u.property.1)
  hdisc_ge1 u := by exact_mod_cast u.property.2
  hdisc_le u := by
    rw [Real.rpow_natCast]
    exact_mod_cast F.discriminant u.val u.property.1
  dyadicSet := window F
  mem_dyadicSet Y u _ := mem_window F Y u
  dyadic_card_le Y hY := by simpa only [zero_add] using card_window F Y hY

theorem hit_iff {T : ℕ} (hp : 1 ≤ T) (m : ℕ) :
    hit F T m ↔ ∃ u : Index F, (T : ℝ) ≤ (dyadic F).disc u ∧ (dyadic F).rad u ∣ m := by
  unfold hit
  constructor
  · rintro ⟨u,hu,ht,h⟩
    exact ⟨⟨u,hu,hp.trans ht⟩,Nat.cast_le.mpr ht,h⟩
  · rintro ⟨u,ht,h⟩
    exact ⟨u.val,u.property.1,Nat.cast_le.mp ht,h⟩

variable (G : Type*) [Group G] [Fintype G] [Nontrivial G] (S : PrimeSet)
  (T : ℝ → ℕ) (hT : Tendsto T atTop atTop)

include hT in
theorem single :
    Tendsto (fun X => eventProb G S X (hit F (T X))) atTop (𝓝 0) := by
  have hh := single_copy_bad_field_prob_tendsto_zero G S (dyadic F)
    (fun X => (T X : ℝ)) (tendsto_natCast_atTop_atTop.comp hT)
  refine hh.congr' ?_
  filter_upwards [hT.eventually (eventually_ge_atTop 1)] with X hx
  exact congrArg (eventProb G S X) (funext fun m => propext (hit_iff F hx m).symm)

end ECPoints.Exclusion

#print axioms ECPoints.Exclusion.dyadic
#print axioms ECPoints.Exclusion.single
