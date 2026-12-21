import Bridge.HaarFiniteHit

/-!
# Simultaneous control of discarded tame tuples

Full means that every nonidentity element is in some local inertia
subgroup. This implies generation and has relative density one.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite.Tame

open Filter Topology
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {X : ℝ}

theorem full_surjective {B : Type*} [Group B] {x : Sample G S X} (h : Full x)
    (f : B →* G) (hmem : ∀ q, (x.2 q).val ∈ f.range) : Function.Surjective f := by
  intro g
  change g ∈ f.range
  by_cases hg : g = 1
  · rw [hg]
    exact Subgroup.one_mem _
  by_contra hmiss
  exact h g hg (fun q hq => hmiss (Subgroup.zpowers_le.mpr (hmem q) hq))

variable (G S)

theorem failure_le (X : ℝ) :
    Fintype.card {x : Sample G S X // ¬Full x} ≤
    ∑ g : {g : G // g ≠ 1}, Fintype.card {x : Sample G S X // Miss g.val x} := by
  let Bad := {x : Sample G S X // ¬Full x}
  let V := Σ g : {g : G // g ≠ 1}, {x : Sample G S X // Miss g.val x}
  have h : ∀ x : Bad, ∃ g : {g : G // g ≠ 1}, Miss g.val x.val := by
    intro x
    by_contra he
    exact x.property (fun g hg hx => he ⟨⟨g,hg⟩,hx⟩)
  choose g hg using h
  let f : Bad → V := fun x => ⟨g x,x.val,hg x⟩
  have hf : Function.Injective f := by
    intro x y he
    have hx := congrArg (fun z : V => z.2.val) he
    exact Subtype.ext hx
  rw [← Fintype.card_sigma]
  exact Fintype.card_le_of_injective f hf

variable [Nontrivial G]

theorem failure_negligible :
    Tendsto (fun X : ℝ => (Fintype.card {x : Sample G S X // ¬Full x} : ℝ) /
      D_sum G S X) atTop (𝓝 0) := by
  obtain ⟨_,hd⟩ := exists_hasLogPowerAsymptotic_D_sum G S
  have hp := eventually_pos_of_log_power hd
  have hu := tendsto_finsetSum Finset.univ fun (g : {g : G // g ≠ 1}) _ =>
    miss_negligible S g.property
  simp only [Finset.sum_const_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hp] with X hX
    exact div_nonneg (Nat.cast_nonneg _) hX.le
  · filter_upwards [hp] with X hX
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast failure_le G S X) hX.le

theorem full_density :
    Tendsto (fun X : ℝ => (Fintype.card {x : Sample G S X // Full x} : ℝ) /
      D_sum G S X) atTop (𝓝 1) := by
  obtain ⟨_,hd⟩ := exists_hasLogPowerAsymptotic_D_sum G S
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (failure_negligible G S)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_pos_of_log_power hd] with X hX
  have he := Fintype.card_congr (Equiv.sumCompl (fun x : Sample G S X => Full x))
  rw [Fintype.card_sum] at he
  have hc := congrArg (Nat.cast : ℕ → ℝ) he
  rw [Nat.cast_add, sample_card] at hc
  apply sub_eq_iff_eq_add.mpr
  rw [← add_div,hc,div_self hX.ne']

theorem eventually_half :
    ∀ᶠ X : ℝ in atTop, 0 < D_sum G S X ∧
      D_sum G S X / 2 ≤ (Fintype.card {x : Sample G S X // Full x} : ℝ) := by
  obtain ⟨_,hd⟩ := exists_hasLogPowerAsymptotic_D_sum G S
  filter_upwards [eventually_pos_of_log_power hd,
    (full_density G S).eventually (Ioi_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num))]
    with X hX hratio
  refine ⟨hX,?_⟩
  have h := (lt_div_iff₀ hX).mp hratio
  linarith

end ECPoints.Conductor.HaarFinite.Tame
#print axioms ECPoints.Conductor.HaarFinite.Tame.full_surjective
#print axioms ECPoints.Conductor.HaarFinite.Tame.failure_negligible
#print axioms ECPoints.Conductor.HaarFinite.Tame.full_density
#print axioms ECPoints.Conductor.HaarFinite.Tame.eventually_half
