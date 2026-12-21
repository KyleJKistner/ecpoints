import Selmer.Selection
import Selmer.Trials

/-!
# A relative error criterion for a possible Frobenius event

Apply the joint counting lower bound twice, to the conditioning event and
to the conditioning event intersected with the target. If the endpoint
error is at most one third of this common floor, both counts are controlled
relatively. The empirical conditional probability then retains at least
half its ideal value. This avoids paying a second factor of D for a rare
target. The final theorem applies the estimate on pretrial histories.
-/

set_option autoImplicit false
noncomputable section

namespace Selmer.Relative

/-- x and y are empirical masses, v and w their ideal counterparts. -/
theorem half_ratio {x y v w e : ℚ} (hv : 0 < v) (hw : 0 < w)
    (hx : |x - v| ≤ e) (hy : |y - w| ≤ e) (ev : 3 * e ≤ v) (ew : 3 * e ≤ w) :
    0 < y ∧ (v / w) / 2 ≤ x / y := by
  have hx' : 2 / 3 * v ≤ x := by linarith only [(abs_le.mp hx).1, ev]
  have hy' : y ≤ 4 / 3 * w := by linarith only [(abs_le.mp hy).2, ew]
  have pos : 0 < y := by linarith only [(abs_le.mp hy).1, ew, hw]
  refine ⟨pos, ?_⟩
  rw [div_div, div_le_div_iff₀ (mul_pos hw (by norm_num)) pos]
  linarith only [mul_le_mul_of_nonneg_left hy' hv.le, mul_le_mul_of_nonneg_right hx' hw.le]

end Selmer.Relative

namespace Selmer.Selection.Model
open Fintype

variable {G M A B : Type*} {p k D : ℕ} [Group G] [Group M]
  [Fintype G] [Fintype M] [Fintype A] [Fintype B] [DecidableEq B] [NeZero p]
  (L : Model G M A B p k)

/-- The endpoint comparison gives relative control for every feasible
event. The nonnegativity of the error follows from the absolute bounds. -/
theorem relative_from_endpoints {μ m : G → ℚ} {I : Interval}
    (hn : L.Raw I μ) (hd : L.Raw I m)
    (a : Vec B p k) (W E : A → Prop) (degree : card M ≤ D)
    (possible : ∃ g, L.condition a (fun x => W x ∧ E x) g)
    (small : 3 * error A p k I ≤ 1 / ((D : ℚ) * ((p^k : ℕ) ^ card B : ℕ))) :
    0 < L.den m a W ∧
      L.frac (uniform G) (uniform G) a W (hit E) / 2 ≤ L.frac μ m a W (hit E) := by
  have hp : 0 < D := Fintype.card_pos.trans_le degree
  have hf : 0 < 1 / ((D : ℚ) * ((p^k : ℕ) ^ card B : ℕ)) :=
    div_pos zero_lt_one (mul_pos (Nat.cast_pos.mpr hp)
      (Nat.cast_pos.mpr (Nat.pow_pos (Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne p))))))
  have cond : ∃ g, L.condition a W g := by
    obtain ⟨g, ha, hw, _⟩ := possible
    exact ⟨g, ha, hw⟩
  have floorW := L.floor_den a W degree cond
  have floorE := L.floor_den a (fun x => W x ∧ E x) degree possible
  rw [← L.hit_eq] at floorE
  have num : |L.tests.sumOn μ a W (hit E) - L.tests.sumOn (uniform G) a W (hit E)| ≤
      error A p k I := by
    rw [← units]
    exact L.tests.difference (fun u c => (hn u c).bound) a W (hit E) (hit_bound E)
  have denom : |L.den m a W - L.den (uniform G) a W| ≤ error A p k I := by
    rw [← units]
    exact L.tests.difference (fun u c => (hd u c).bound) a W (fun _ => 1)
      (fun _ => by rw [abs_of_pos (zero_lt_one : (0 : ℚ) < 1)])
  exact Relative.half_ratio (hf.trans_le floorE) (hf.trans_le floorW) num denom
    (small.trans floorE) (small.trans floorW)

/-- A positive denominator and probability in [1/(2D),1]. The denominator
keeps omitted primes, while the numerator may assign them zero weight. -/
theorem positive_from_endpoints {μ m : G → ℚ} {I : Interval}
    (hm : ∀ g, 0 ≤ μ g ∧ μ g ≤ m g) (hn : L.Raw I μ) (hd : L.Raw I m)
    (a : Vec B p k) (W E : A → Prop) (degree : card M ≤ D)
    (possible : ∃ g, L.condition a (fun x => W x ∧ E x) g)
    (small : 3 * error A p k I ≤ 1 / ((D : ℚ) * ((p^k : ℕ) ^ card B : ℕ))) :
    0 < L.den m a W ∧ 1 / (2 * (D : ℚ)) ≤ L.frac μ m a W (hit E) ∧
      L.frac μ m a W (hit E) ≤ 1 := by
  obtain ⟨pos, half⟩ := L.relative_from_endpoints hn hd a W E degree possible small
  refine ⟨pos, ?_, ?_⟩
  · rw [mul_comm 2, div_mul_eq_div_div]
    exact (div_le_div_of_nonneg_right (L.prob a W E degree possible) (by norm_num)).trans half
  · exact div_le_one_of_le₀ ((le_abs_self _).trans
      (L.tests.numerator hm a W (hit E) (hit_bound E))) pos.le

end Selmer.Selection.Model

namespace Selmer.Relative
open Selection Selection.Model Trials Fintype

/-- Evidence for a single trial. Even the finite groups, width predicates,
target and interval may vary across histories. The final identity identifies
the empirical ratio on this history with the measured next-draw frequency.
It involves the entire pretrial mass, including all later continuations. -/
inductive Endpoint (D : ℕ) (history accepted : ℚ) : Prop where
  | of_counts {G M A B : Type} {p k : ℕ} [Group G] [Group M]
      [Fintype G] [Fintype M] [Fintype A] [Fintype B] [DecidableEq B] [NeZero p]
      (L : Model G M A B p k) {μ m : G → ℚ} {I : Interval}
      (hm : ∀ g, 0 ≤ μ g ∧ μ g ≤ m g) (hn : L.Raw I μ) (hd : L.Raw I m)
      (a : Vec B p k) (W E : A → Prop) (degree : card M ≤ D)
      (possible : ∃ g, L.condition a (fun x => W x ∧ E x) g)
      (small : 3 * error A p k I ≤ 1 / ((D : ℚ) * ((p^k : ℕ) ^ card B : ℕ)))
      (identity : accepted = history * L.frac μ m a W (hit E))

theorem Endpoint.lower {D : ℕ} {history accepted : ℚ}
    (h : Endpoint D history accepted) (h₀ : 0 ≤ history) :
    (1 / (2 * (D : ℚ))) * history ≤ accepted := by
  cases h with
  | of_counts L hm hn hd a W E degree possible small identity =>
    have H := L.positive_from_endpoints hm hn hd a W E degree possible small
    rw [identity, mul_comm history]
    exact mul_le_mul_of_nonneg_right H.2.1 h₀

variable {Ω H : Type*} [Fintype Ω] (P : Search Ω H) (ν : Law Ω) {D s r : ℕ}

/-- Repeated draws contribute zero to the hit count. There is no
conditioning on subsequent avoidance of repetitions or exceptions. -/
def Counts (s r D : ℕ) : Prop :=
  ∀ i < s, ∀ j < r, ∀ x, P.pending r i j x → ¬(P.trial i j x).exceptional →
    Endpoint D (ν.mass (fun y => P.seen i j y = P.seen i j x))
      (ν.mass (fun y => P.seen i j y = P.seen i j x ∧
        (P.trial i j y).hit ∧ ¬(P.trial i j y).repeated))

theorem lower (h : Counts P ν s r D) :
    P.Lower ν s r (1 / (2 * (D : ℚ))) := by
  intro i hi j hj x hx ok
  exact ((h i hi j hj x hx ok).lower (ν.mass_nonneg _)).trans
    (ν.mono (fun _ hy => ⟨hy.1, hy.2.1⟩))

/-- Raw endpoint hypotheses suffice for the adaptive array search.
The total mass of discarded paths appears only once. -/
theorem failure [Fintype H] (hd : 0 < D) (adapt : P.Adapted s r) (h : Counts P ν s r D)
    {target discard : Ω → Prop} (covers : P.Covers s r target discard) :
    ν.mass (fun x => discard x ∨ (target x ∧ ¬P.found s r x)) ≤
      ν.mass discard + s * (1 - 1 / (2 * (D : ℚ)))^r :=
  P.loss ν adapt (lower P ν h) (rate_le_one hd) covers

end Selmer.Relative

#print axioms Selmer.Relative.half_ratio
#print axioms Selmer.Selection.Model.relative_from_endpoints
#print axioms Selmer.Selection.Model.positive_from_endpoints
#print axioms Selmer.Relative.Endpoint.lower
#print axioms Selmer.Relative.lower
#print axioms Selmer.Relative.failure
