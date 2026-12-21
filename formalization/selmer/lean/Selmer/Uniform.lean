import Selmer.Selection
import Selmer.Rates

/-!
# Uniform prime selection under raw class count estimates

The fields, positions, evaluations, widths and target events may depend
on the current history. The threshold is independent of all these choices.
The size and error bounds for the underlying interval and the two sets
of endpoint inequalities are external arithmetic and analytic hypotheses.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Selection.Model
open Fintype
open scoped Classical

universe uG uM uA uB

/-- For m, D, Q and the indicated growth constants fixed, one cutoff
works for every feasible event in every admissible model, for every
bounded rational class function, and for every interval satisfying the
unconditioned analytic estimates. The number of vectors may grow with T.
The base of the scalar ring and the precision may vary subject to p^k ≤ Q.
The conclusion concerns the interval mass before removing exposed primes
and the test mean assigning those primes value zero. -/
theorem uniform_selection {m D Q : ℕ} (hm : 0 < m) (hD : 0 < D) (hQ : 0 < Q)
    (d c b₀ l : ℕ) {ε K : ℚ} (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀,
      ∀ {G : Type uG} {M : Type uM} {A : Type uA} {B : Type uB} {p k : ℕ}
        [Fintype G] [Fintype M] [Fintype A] [Fintype B] [DecidableEq B]
        [Group G] [Group M] [NeZero p]
        (L : Model G M A B p k) (I : Interval) (μ ν : G → ℚ)
        (a : Vec B p k) (W : A → Prop),
      card B ≤ T^2 + b₀ → card M ≤ D → p^k ≤ Q → Function.Surjective L.cl →
      (∀ g, 0 ≤ μ g ∧ μ g ≤ ν g) → L.Raw I μ → L.Raw I ν →
      Rates.scale m T ≤ I.hi - I.lo →
      I.error ≤ Rates.loss d c T / Rates.scale m T →
      (∃ g, L.condition a W g) →
      0 < L.den ν a W ∧
      K * Rates.loss l 0 T < (I.hi - I.lo) * L.den ν a W ∧
      (∀ f : A → ℚ, (∀ x, |f x| ≤ 1) →
        (T : ℚ)^2 * |L.frac μ ν a W f - L.frac (uniform G) (uniform G) a W f| < ε) ∧
      (∀ E : A → Prop, (∃ g, L.condition a (fun x => W x ∧ E x) g) →
        1 / (2 * (D : ℚ)) < L.frac μ ν a W (hit E)) := by
  let δ := min ε (1 / (2 * (D : ℚ)))
  have hδ : 0 < δ := lt_min hε (one_div_pos.mpr (by positivity))
  obtain ⟨N,hN⟩ := Rates.uniform.{uG,uA,uA,uB,uB} hm hD hQ d c b₀ (D * Q) l hδ hK
  refine ⟨N+1, ?_⟩
  intro T hT G M A B p k _ _ _ _ _ _ _ _ L I μ ν a W hb hdeg hq hcl hw hμ hν hs he ha
  have hc : card (A × ZMod (p^k)) ≤ D * Q := by
    rw [card_prod, ZMod.card]
    exact Nat.mul_le_mul ((card_le_of_surjective L.cl hcl).trans hdeg) hq
  have hflo : 1 / ((D : ℚ) * (Q : ℚ)^card B) ≤ L.den (uniform G) a W := by
    apply le_trans _ (L.floor_den a W hdeg ha)
    have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    apply div_le_div₀ zero_le_one le_rfl (by positivity)
    rw [← Nat.cast_pow Q]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.pow_le_pow_left hq _)) (by positivity)
  have aux := fun (f : A → ℚ) (hf : ∀ x, |f x| ≤ 1) =>
    hN T (by omega) _ hb L.tests μ ν (uniform G) a W f I.hi I.lo I.upper I.lower I.loss
      hc hw hf hμ hν hs he hflo
  obtain ⟨hpos,hcount,_⟩ := aux (hit W) (hit_bound W)
  refine ⟨hpos,hcount,fun f hf => (aux f hf).2.2.trans_le (min_le_left _ _),?_⟩
  intro E hE
  have hyes := L.prob a W E hdeg hE
  have ht : 1 ≤ (T : ℚ)^2 := one_le_pow₀ (Nat.one_le_cast.mpr (by omega))
  have hj : |L.frac μ ν a W (hit E) - L.frac (uniform G) (uniform G) a W (hit E)| <
      1 / (2 * (D : ℚ)) := ((le_mul_of_one_le_left (abs_nonneg _) ht).trans_lt
        (aux (hit E) (hit_bound E)).2.2).trans_le (min_le_right _ _)
  have hsum : 2 * (1 / (2 * (D : ℚ))) = 1 / D := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℚ) ≠ 0)]
  linarith only [hyes, (abs_lt.mp hj).1, hsum]

end Selmer.Selection.Model
#print axioms Selmer.Selection.Model.uniform_selection
