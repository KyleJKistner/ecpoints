import MRField.Typical

/-!
# Uniform exceptional proportion with an enlarged cutoff
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRField.Euler
open Finset Real Filter
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {A c H X : ℝ}
open scoped Topology
variable {L : V → Type} [∀ v, Fintype (L v)]
variable {T U M : ℝ} {J i : ℕ}

/-- A supply of distinguished local labels up to the smaller cutoff
and an upper bound for all local labels up to the larger one. -/
structure Profile (q w : V → ℝ) (P : ∀ v, L v → Prop) (D : Finset V)
    (X T A M c z : ℝ) : Prop where
  upper : Upper q w D A
  size : ∀ v ∈ D, w v = Fintype.card (L v)
  bound : ∀ v ∈ D, w v ≤ M
  cap : ∀ v ∈ D, q v ≤ T*X
  supply : ∀ y, z ≤ y → y ≤ X → c*y ≤ theta q (marked P) D y

theorem profile (q w : V → ℝ) (P : ∀ v, L v → Prop)
    (ht : 1 ≤ T) (ha : 0 < A) (hm : 0 ≤ M) (hc : 0 < c) (hq : ∀ v, 2 ≤ q v) (z : ℝ) :
    ∃ H a b : ℝ, 2 ≤ H ∧ 0 < a ∧ 0 < b ∧
      ∀ J : ℕ, 0 < J → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ D : Finset V, Profile q w P D X T A M c z →
      size ((words q L D (T*X)).filter (fun x =>
        ¬ Typical q P D H a b J (depth H X) x)) ≤ ε * mass q w D X := by
  let H := max (max 2 T) (max z (2*A/c))
  have hh : 2 ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have hh' := one_lt_two.trans_le hh
  have hT : T ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have hz : z ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hA : 2*A ≤ c*H := by
    rw [mul_comm c]
    exact (div_le_iff₀ hc).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hp := minor_pos hc hh' hm
  refine ⟨H,major A H,minor c H M,hh,major_pos ha hh,hp,?_⟩
  intro J hj ε he
  obtain ⟨U,_,u⟩ := controls q w ha hc ht z
  have t := depth_tendsto hh'
  have e := (error_tendsto A T U hp hj).comp t
  filter_upwards [u,eventually_ge_atTop H,e.eventually (gt_mem_nhds he),
    t.eventually (eventually_ge_atTop 1),
    ((quotient_grows hj).comp t).eventually (eventually_ge_atTop 1)]
    with X hU hx hε hi hJ D d
  have hb : Control q w D X T A U := by
    apply hU D d.upper d.cap
    intro y hy hy'
    refine (d.supply y hy hy').trans (theta_compare d.upper.one ?_ y)
    intro v hv
    rw [d.size v hv,marked,Nat.cast_le]
    exact (card_filter_le _ _).trans_eq card_univ
  have hD := fun v hv => (d.cap v hv).trans
    (scaled_edge hh' hT ((zero_lt_one.trans hh').le.trans hx))
  have hl := fun y hy (hy' : y ≤ edge H (depth H X)) => d.supply y (hz.trans hy) (hy'.trans (edge_le hh' hx))
  exact (atypical P d.size hb hm d.bound hh hq hc hA hi hJ hD hl).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hε) (mass_nonneg d.upper.nonneg _ _))

end MRField.Euler
#print axioms MRField.Euler.profile
