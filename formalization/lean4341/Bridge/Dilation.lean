import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Deletion of one conductor prime

A(X) = Z(X) + w Z(X/q) separates the contributions at q. Regular
variation of the common denominator at this one fixed q determines the
limiting share of Z. It suffices to work away from the small primes.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ECPoints.Conductor
open Filter Topology

theorem contract {u f r : ℝ → ℝ} {q b : ℝ}
    (hq : 0 < q) (hb : 0 < b) (hu : ∀ᶠ x in atTop, |u x| ≤ b)
    (hf : Tendsto f atTop (𝓝 0))
    (hr : ∀ᶠ x in atTop, |r x| ≤ 1 / 4)
    (he : ∀ᶠ x in atTop, u x = f x - r x * u (x / q)) :
    Tendsto u atTop (𝓝 0) := by
  have hq' : Tendsto (fun x : ℝ => x / q) atTop atTop := tendsto_id.atTop_div_const hq
  have half (a : ℝ) (ha : 0 < a) (h : ∀ᶠ x in atTop, |u x| ≤ a) :
      ∀ᶠ x in atTop, |u x| ≤ a / 2 := by
    have ht := (Metric.tendsto_nhds.mp hf) (a / 4) (by positivity)
    filter_upwards [ht,hr,he,hq'.eventually h] with x hx hrx hex hux
    rw [Real.dist_eq,sub_zero] at hx
    rw [hex]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have hp := mul_le_mul hrx hux (abs_nonneg _) (by norm_num)
    linarith
  have hpow (n : ℕ) : ∀ᶠ x in atTop, |u x| ≤ (1/2 : ℝ)^n * b := by
    induction n with
    | zero => simpa using hu
    | succ n ih =>
      rw [pow_succ, mul_right_comm, ← div_eq_mul_one_div]
      exact half _ (by positivity) ih
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const b
  obtain ⟨n,hn⟩ := (hl.eventually_lt_const (by simpa using hε : 0 * b < ε)).exists
  filter_upwards [hpow n] with x hx
  rw [Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt hx hn

theorem delete {A Z D : ℝ → ℝ} {q w c : ℝ}
    (hq : 0 < q) (hw : 0 ≤ w) (hs : w / q < 1 / 4)
    (hd : ∀ᶠ x in atTop, 0 < D x)
    (hr : Tendsto (fun x => D (x/q) / D x) atTop (𝓝 (1/q)))
    (ha : Tendsto (fun x => A x / D x) atTop (𝓝 c))
    (hz : ∀ᶠ x in atTop, 0 ≤ Z x ∧ Z x ≤ A x)
    (he : ∀ᶠ x in atTop, A x = Z x + w * Z (x/q)) :
    Tendsto (fun x => Z x / D x) atTop (𝓝 (c / (1 + w/q))) := by
  let t := c / (1 + w/q)
  let r x := w * (D (x/q) / D x)
  let u x := Z x / D x - t
  let f x := A x / D x - (1 + r x) * t
  have hq' : Tendsto (fun x : ℝ => x / q) atTop atTop := tendsto_id.atTop_div_const hq
  have hlim : Tendsto r atTop (𝓝 (w/q)) := by simpa only [r, mul_one_div] using hr.const_mul w
  have hsmall : ∀ᶠ x in atTop, |r x| ≤ 1 / 4 :=
    (hlim.abs.eventually_lt_const (by rw [abs_of_nonneg (by positivity)]; exact hs)).mono
      (fun _ h => h.le)
  have h0 : Tendsto f atTop (𝓝 0) := by
    have ht : (1 + w / q) * t = c := mul_div_cancel₀ c (by positivity)
    simpa only [ht,sub_self] using ha.sub ((hlim.const_add 1).mul_const t)
  have hb : ∀ᶠ x in atTop, |u x| ≤ |c| + 1 + |t| := by
    filter_upwards [hz,hd,ha.eventually_lt_const (show c < |c|+1 by linarith [le_abs_self c])]
      with x hx hx' hax
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (div_nonneg hx.1 hx'.le)]
    exact add_le_add_left ((div_le_div_of_nonneg_right hx.2 hx'.le).trans hax.le) _
  have h : Tendsto u atTop (𝓝 0) := by
    apply contract hq (by positivity) hb h0 hsmall
    filter_upwards [he,hd,hq'.eventually hd] with x hx dx dq
    unfold u f r
    rw [hx]
    field_simp
    ring
  simpa [u,t] using h.add_const t

end ECPoints.Conductor

#print axioms ECPoints.Conductor.contract
#print axioms ECPoints.Conductor.delete
