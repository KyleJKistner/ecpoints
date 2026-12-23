import MRChecks.Forcing
import MRChecks.Bipair
import MRChecks.Blocks
import MRChecks.Conclusion

/-!
# Deriving the selection hypothesis from data on the two blocks

The probability bound here does not assume successful steps. It uses monotone
bounded scores, simultaneous generation by the two blocks, and finite trials
and face data for each form that is nonzero. The existence of such data for
the arithmetic problem is a mathematical input.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.Endpoint

open MeasureTheory Filter MRChecks.Blocks MRChecks.Support MRChecks.Conclusion
open scoped MeasureTheory

variable {Ω : Type} {ambient : MeasurableSpace Ω}
    (μ : Measure Ω) (p : ℕ) [Fact p.Prime]
    {k M colors : ℕ} (S : Schedule k M colors)
    (seq : Order k → ℕ → MeasurableSpace Ω) (B E : Set Ω) (cap : ℕ)

/-- Sufficient data on a positive refinement. The same two scores and
coloring work for all orders. One system of projected coefficient spaces
must work for *both* steps of a pair. -/
structure Supply where
  colorsAt : Fin k → Fin colors
  left : Set (Fin k) → ℕ
  right : Set (Fin k) → ℕ
  lmono : Monotone left
  rmono : Monotone right
  bound : ∀ D, left D + right D ≤ cap
  data : ∀ i < M, ∀ w : Order k,
    left (first w (S.n i)) = left (front w (S.n i+2)) →
    right (second w (S.n i)) = right (front w (S.n i+2)) →
    ∀ z a b, Triple colorsAt w (S.n i) z a b →
    ∃ U : Bipair.System p k, Bipair.generates U (first w (S.n i)) (second w (S.n i)) ∧
      ∀ d ≤ 1, Bipair.detected U (first w (S.n i)) (second w (S.n i)) d →
      Nonempty (Forcing.Experiment μ p B E (seq w (S.n i+d)) (seq w (S.n i+d+1)))

variable [IsProbabilityMeasure μ]

/-- For each order and scale choose a place in the adjacent pair.
Only a usable scale requires success. -/
theorem place (hp : 2 < p) (hB : MeasurableSet[ambient] B)
    (h : ∀ w j, j < k → seq w j ≤ seq w (j+1))
    (hr : ∀ w j, j ≤ k → seq w j ≤ ambient)
    (A : Supply μ p S seq B E cap) (w : Order k) (i : ℕ) :
    ∃ j : ℕ, (S.n i ≤ j ∧ j ≤ S.n i+1) ∧
      ∀ᵐ x ∂μ, x ∈ E → i < M →
        A.left (first w (S.n i)) = A.left (front w (S.n i+2)) →
        A.right (second w (S.n i)) = A.right (front w (S.n i+2)) →
        x ∈ wins μ (p : ℝ) (seq w j) (seq w (j+1)) B := by
  by_cases use : i < M ∧
      A.left (first w (S.n i)) = A.left (front w (S.n i+2)) ∧
      A.right (second w (S.n i)) = A.right (front w (S.n i+2))
  · obtain ⟨hi,hl,hr'⟩ := use
    obtain ⟨z,a,b,ht⟩ := three A.colorsAt w _ (S.fits i hi) (by simpa using S.many i hi)
    obtain ⟨U,hgen,tests⟩ := A.data i hi w hl hr' z a b ht
    have odd : (2 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_two, ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hp
    have found : ∃ d ≤ 1, Bipair.detected U (first w (S.n i)) (second w (S.n i)) d := by
      rcases Bipair.consecutive U _ _ odd hgen with a0 | a1
      · exact ⟨0,by decide,a0⟩
      · exact ⟨1,le_rfl,a1⟩
    obtain ⟨d,hd,good⟩ := found
    obtain ⟨experiment⟩ := tests d hd good
    have fits := S.fits i hi
    have force := Forcing.success μ p B E _ _ (hr w (S.n i+d+1) (by omega))
      (h w (S.n i+d) (by omega)) hB experiment
    refine ⟨S.n i+d,by omega,?_⟩
    filter_upwards [force] with x hx he _ _ _
    exact hx he
  · refine ⟨S.n i,by omega,?_⟩
    filter_upwards with x _ hi a b
    exact False.elim (use ⟨hi,a,b⟩)

theorem selection (hp : 2 < p) (hB : MeasurableSet[ambient] B)
    (h : ∀ w j, j < k → seq w j ≤ seq w (j+1))
    (hr : ∀ w j, j ≤ k → seq w j ≤ ambient)
    (A : Supply μ p S seq B E cap) :
    ∀ᵐ x ∂μ, x ∈ E → Selected μ p seq B k M cap x := by
  classical
  choose j js jt using place μ p S seq B E cap hp hB h hr A
  have hsim := ae_all_iff.mpr (fun w => ae_all_iff.mpr (jt w))
  filter_upwards [hsim] with x hx he
  refine ⟨fun i w => A.left (first w (S.n i)),fun i w => A.right (second w (S.n i)),
    fun i w => A.left (front w (S.n i+2)),fun i w => A.right (front w (S.n i+2)),
    fun i => exchange k (S.n (i+1)/8),j,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun i _ w => A.lmono (included w (S.n i)).1
  · exact fun i _ w => A.rmono (included w (S.n i)).2
  · exact fun i hi w => A.lmono (to_next w (S.gap i _ (by omega) hi) (S.fits _ hi)).1
  · exact fun i hi w => A.rmono (to_next w (S.gap i _ (by omega) hi) (S.fits _ hi)).2
  · exact fun i _ w => A.bound _
  · exact fun w => (distinct S (j w) (fun i _ => js w i)).1
  · exact fun w => (distinct S (j w) (fun i _ => js w i)).2
  · exact fun w i hi => hx w i he hi

/-- An endpoint independent of the probability of the refinement. -/
theorem estimate (hp : 2 < p) (hB : MeasurableSet[ambient] B)
    (h : ∀ w j, j < k → seq w j ≤ seq w (j+1))
    (hr : ∀ w j, j ≤ k → seq w j ≤ ambient)
    (refine_event : 0 < μ (low μ p seq B k M cap) →
      ∃ E', 0 < μ E' ∧ E' ≤ᵐ[μ] low μ p seq B k M cap ∧
        Nonempty (Supply μ p S seq B E' cap)) :
    μ.real B * ((M:ℝ) - cap) ≤ 1 / ((p:ℝ) - 1) := by
  have one : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  refine criterion μ p seq B k one hB h hr M cap ?_
  intro low_pos
  obtain ⟨E',pos,inside,⟨A⟩⟩ := refine_event low_pos
  have ae := selection μ p S seq B E' cap hp hB h hr A
  by_contra miss
  have empty : ∀ᵐ x ∂μ, x ∉ E' := by
    filter_upwards [inside,ae] with x ha hb he
    exact miss ⟨x,ha he,hb he⟩
  rw [ae_iff] at empty
  exact (ne_of_gt pos) (by simpa using empty)

end MRChecks.Endpoint
#print axioms MRChecks.Endpoint.estimate
