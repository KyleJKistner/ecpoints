import Bridge.HaarFiniteBoxes

/-!
# Charging pre-bit failures

One common exceptional event is charged once. The remaining losses can
be supplied per target from adaptive sampling, or from the simultaneous
search bound in Selmer.Trials. All losses use the original denominator.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor.HaarFinite

open ECPoints.Statement Selmer Filter Topology
open scoped Classical

variable {α H B T K J : Type*} {S : Set α} [Fintype H] [Fintype B] [Nonempty B]
  [Fintype K]

/-- Successful histories may use overlapping arrays. Inactive histories
are retained whenever they avoid the common exceptional event. -/
def survives (active discard : H → Prop) (found : K → H → Prop) (h : H) : Prop :=
  ¬discard h ∧ (active h → ∀ k, found k h)

omit [Fintype H] in
theorem not_survives (active discard : H → Prop) (found : K → H → Prop) (h : H) :
    ¬survives active discard found h ↔ discard h ∨ (active h ∧ ¬∀ k, found k h) := by
  unfold survives
  tauto

namespace PreBits

variable (D : PreBits S H B) (hS : S.Finite) (hN : S.Nonempty)
  (active discard : H → Prop) (found : K → H → Prop)

include hS in
/-- The failure input may include extra losses. In particular the archive's
adaptive bound includes failures on the exceptional and repeated paths. -/
theorem failures_le (fail : K → H → Prop)
    (covers : ∀ k h, ¬discard h → active h → ¬found k h → fail k h)
    (cost : K → ℚ) (hcost : ∀ k, Support.mass D.weight (fail k) ≤ cost k) :
    Support.mass D.weight (fun h => ¬survives active discard found h) ≤
      Support.mass D.weight discard + ∑ k, cost k := by
  have hc : ∀ h, ¬survives active discard found h → discard h ∨ ∃ k, fail k h := by
    intro h hfail
    by_cases hd : discard h
    · exact Or.inl hd
    obtain ⟨ha, hn⟩ := ((not_survives active discard found h).mp hfail).resolve_left hd
    obtain ⟨k, hk⟩ := not_forall.mp hn
    exact Or.inr ⟨k, covers k h hd ha hk⟩
  refine ((D.law hS).union hc).trans (add_le_add le_rfl ?_)
  refine (Support.mass_cover D.nonneg Finset.univ fail ?_).trans ?_
  · rintro h ⟨k, hk⟩
    exact ⟨k, Finset.mem_univ _, hk⟩
  · exact Finset.sum_le_sum fun k _ => hcost k

include hS hN in
theorem discarded_le_failures (fail : K → H → Prop)
    (covers : ∀ k h, ¬discard h → active h → ¬found k h → fail k h)
    (cost : K → ℚ) (hcost : ∀ k, Support.mass D.weight (fail k) ≤ cost k)
    (code : {h // survives active discard found h} → B → T) (keep : α → Prop) :
    (D.restrict (survives active discard found) code).discarded keep ≤
      D.initialLoss keep + ((Support.mass D.weight discard + ∑ k, cost k : ℚ) : ℝ) :=
  (D.discarded_le _ code hS hN keep).trans (add_le_add le_rfl
    (Rat.cast_le.mpr (D.failures_le hS active discard found fail covers cost hcost)))

variable [Fintype J] (P : K → Trials.Search H J) (s r M : K → ℕ)
  (hM : ∀ k, 0 < M k)
  (adapt : ∀ k, (P k).Adapted (s k) (r k))
  (sample : ∀ k, (P k).Sampling (D.law hS) (s k) (r k) (M k))
  (covers : ∀ k, (P k).Covers (s k) (r k) active discard)

/-- The geometric block loss at rate 1/(2M), with target-dependent
degree bounds, numbers of positions and numbers of trials. -/
def trialCost (s r M : K → ℕ) : ℚ :=
  ∑ k, (s k : ℚ) * (1 - 1 / (2 * (M k : ℚ))) ^ r k

/-- A single number of trials can be chosen before the marked sample,
provided the degree bounds and the target sizes are already fixed. -/
theorem trialCost_eventually_lt (s M : K → ℕ) (hM : ∀ k, 0 < M k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (trialCost s (fun _ => n) M : ℝ) < ε := by
  let b (k : K) : ℝ := ((1 - 1 / (2 * (M k : ℚ)) : ℚ) : ℝ)
  have h (k : K) : Tendsto (fun n : ℕ => (s k : ℝ) * b k ^ n) atTop (𝓝 0) := by
    have hn : 0 ≤ b k := Rat.cast_nonneg.mpr (sub_nonneg.mpr (Trials.rate_le_one (hM k)))
    have hp : 0 < (M k : ℚ) := Nat.cast_pos.mpr (hM k)
    have hl : b k < 1 := by
      have hl' : 1 - 1 / (2 * (M k : ℚ)) < 1 := sub_lt_self _ (by positivity)
      unfold b
      exact_mod_cast hl'
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hn hl).const_mul (s k : ℝ)
  have hall := tendsto_finsetSum Finset.univ fun k _ => h k
  simp only [Finset.sum_const_zero] at hall
  simpa only [trialCost, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow] using
    hall.eventually_lt_const hε

include hM adapt sample covers in
theorem trial_failures_le :
    Support.mass D.weight (fun h =>
      ¬survives active discard (fun k => (P k).found (s k) (r k)) h) ≤
      Support.mass D.weight discard + trialCost s r M := by
  simp_rw [not_survives]
  exact Trials.simultaneous (D.law hS) P s r M hM adapt sample covers

include hN hM adapt sample covers in
/-- Transfer the nested search estimate directly to the discarded mass
in the fair-switch Fourier theorem. -/
theorem discarded_le_trials
    (code : {h // survives active discard (fun k => (P k).found (s k) (r k)) h} → B → T)
    (keep : α → Prop) :
    (D.restrict (survives active discard (fun k => (P k).found (s k) (r k))) code).discarded keep ≤
      D.initialLoss keep + ((Support.mass D.weight discard + trialCost s r M : ℚ) : ℝ) :=
  (D.discarded_le _ code hS hN keep).trans (add_le_add le_rfl
    (Rat.cast_le.mpr (D.trial_failures_le hS active discard P s r M hM adapt sample covers)))

end PreBits
end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.PreBits.failures_le
#print axioms ECPoints.Conductor.HaarFinite.PreBits.discarded_le_failures
#print axioms ECPoints.Conductor.HaarFinite.PreBits.trialCost_eventually_lt
#print axioms ECPoints.Conductor.HaarFinite.PreBits.trial_failures_le
#print axioms ECPoints.Conductor.HaarFinite.PreBits.discarded_le_trials
