import Bridge.Dilation
import Bridge.PrimeReciprocal

/-!
# Avoidance of a local mark is negligible

Only fixed primes and fixed dilations occur. The total-count hypothesis
is regular variation at each such prime. No uniform asymptotic, pairwise
probability estimates or prescribed rate of growth of the sieve is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ECPoints.Conductor
open Filter Topology

abbrev PrimeSet := Finset Nat.Primes

/-- D counts the full sample. A excludes a chosen mark on a finite
list. Z further requires trivial inertia at one new prime q. -/
structure Sieve (m : ℕ) (S : PrimeSet) (D : ℝ → ℝ) (A : PrimeSet → ℝ → ℝ) : Prop where
  pos : ∀ᶠ x in atTop, 0 < D x
  empty : ∀ᶠ x in atTop, A ∅ x = D x
  scale : ∀ q : Nat.Primes, q ∉ S → (q.val : ZMod m) = 1 →
    Tendsto (fun x => D (x/q.val) / D x) atTop (𝓝 (1/(q.val : ℝ)))
  split : ∀ T : PrimeSet, (∀ p ∈ T, p ∉ S ∧ (p.val : ZMod m) = 1) →
    ∀ q : Nat.Primes, q ∉ S → (q.val : ZMod m) = 1 → q ∉ T →
      ∃ (Z : ℝ → ℝ) (w a : ℝ), 1 ≤ a ∧ a ≤ w ∧ w / q.val < 1 / 4 ∧
        (∀ᶠ x in atTop, 0 ≤ Z x ∧ Z x ≤ A T x) ∧
        (∀ᶠ x in atTop, A T x = Z x + w * Z (x/q.val)) ∧
        ∀ᶠ x in atTop, A (insert q T) x = A T x - a * Z (x/q.val)

variable {D A Z : ℝ → ℝ} {q w a c : ℝ}

theorem share (hq : 0 < q) (hw : 1 ≤ a) (ha : a ≤ w) (hs : w / q < 1 / 4)
    (hd : ∀ᶠ x in atTop, 0 < D x)
    (hr : Tendsto (fun x => D (x/q) / D x) atTop (𝓝 (1/q)))
    (hc : Tendsto (fun x => A x / D x) atTop (𝓝 c))
    (hz : ∀ᶠ x in atTop, 0 ≤ Z x ∧ Z x ≤ A x)
    (he : ∀ᶠ x in atTop, A x = Z x + w * Z (x/q)) :
    Tendsto (fun x => (A x - a * Z (x/q)) / D x) atTop (𝓝 (c * (1 - a / (q+w)))) := by
  have hw' : 0 ≤ w := by linarith
  have hq' : Tendsto (fun x : ℝ => x / q) atTop atTop := tendsto_id.atTop_div_const hq
  have ht := delete hq hw' hs hd hr hc hz he
  have hh := hc.sub ((((ht.comp hq').mul hr)).const_mul a)
  have hid : c - a * (c / (1 + w/q) * (1/q)) = c * (1 - a/(q+w)) := by
    field_simp
  rw [hid] at hh
  refine hh.congr' ?_
  filter_upwards [hd,hq'.eventually hd] with x dx dq
  simp only [Function.comp_apply]
  field_simp

theorem decay (hq : 0 < q) (hw : 1 ≤ a) (ha : a ≤ w) (hs : w / q < 1 / 4) :
    0 ≤ 1 - a/(q+w) ∧ (1 - a/(q+w)) * (1 + 1/q/2) ≤ 1 := by
  have hw' : 0 ≤ w := by linarith
  constructor
  · apply sub_nonneg.mpr
    exact (div_le_one (by positivity)).mpr (by linarith)
  · have h := (div_lt_iff₀ hq).mp hs
    field_simp
    nlinarith

namespace Sieve
variable {m : ℕ} {S : PrimeSet} {C : PrimeSet → ℝ → ℝ} (h : Sieve m S D C)
include h

theorem limiting (T : PrimeSet) (ht : ∀ p ∈ T, p ∉ S ∧ (p.val : ZMod m) = 1) :
    ∃ c : ℝ, 0 ≤ c ∧ c * (1 + (∑ p ∈ T, 1 / (p.val : ℝ)) / 2) ≤ 1 ∧
      Tendsto (fun x => C T x / D x) atTop (𝓝 c) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨1, zero_le_one, by simp, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [h.empty,h.pos] with x he hx
    rw [he,div_self hx.ne']
  | @insert p T hp ih =>
    have he : ∀ r ∈ T, r ∉ S ∧ (r.val : ZMod m) = 1 :=
      fun r hr => ht r (Finset.mem_insert_of_mem hr)
    obtain ⟨hs,hm⟩ := ht p (Finset.mem_insert_self ..)
    obtain ⟨Z,w,a,ha,hw,hs',hz,he',ha'⟩ := h.split T he p hs hm hp
    obtain ⟨c,hc,hb,hl⟩ := ih he
    have hq : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    obtain ⟨hn,hd⟩ := decay hq ha hw hs'
    refine ⟨c * (1 - a / (p.val+w)),mul_nonneg hc hn,?_,?_⟩
    · rw [Finset.sum_insert hp]
      let b := (∑ r ∈ T, 1 / (r.val : ℝ)) / 2
      let t := 1 / (p.val : ℝ) / 2
      have hb' : 0 ≤ b := by unfold b; positivity
      have hz' : 0 ≤ t := by unfold t; positivity
      rw [add_div]
      change _ * (1 + (t + b)) ≤ 1
      have hu : 1 + (t+b) ≤ (1+t)*(1+b) := by nlinarith
      refine (mul_le_mul_of_nonneg_left hu (mul_nonneg hc hn)).trans ?_
      rw [← mul_assoc, mul_assoc c]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hc)
        (show 0 ≤ 1+b by positivity)).trans (by simpa [b] using hb)
    · refine (share hq ha hw hs' h.pos (h.scale p hs hm) hl hz he').congr' ?_
      filter_upwards [ha'] with x hx
      rw [hx]

theorem negligible [NeZero m] (f : ℝ → ℝ)
    (hn : ∀ᶠ x in atTop, 0 ≤ f x)
    (hf : ∀ T : PrimeSet, (∀ p ∈ T, p ∉ S ∧ (p.val : ZMod m) = 1) →
      ∀ᶠ x in atTop, f x ≤ C T x / D x) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T,ht,hb⟩ := Progression.large (1 : ZMod m) isUnit_one S (2 / ε)
  obtain ⟨c,_,hc,hl⟩ := h.limiting T ht
  have hlt : c < ε := by
    have hu := (div_lt_iff₀ hε).mp hb
    by_contra! he
    have hsum : 0 ≤ 1 + (∑ p ∈ T, 1 / (p.val : ℝ)) / 2 := by positivity
    have := mul_le_mul_of_nonneg_right he hsum
    nlinarith
  filter_upwards [hn,hf T ht,hl.eventually_lt_const hlt] with x hx hu hv
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hx]
  exact lt_of_le_of_lt hu hv

end Sieve
end ECPoints.Conductor

#print axioms ECPoints.Conductor.Sieve.limiting
#print axioms ECPoints.Conductor.Sieve.negligible
