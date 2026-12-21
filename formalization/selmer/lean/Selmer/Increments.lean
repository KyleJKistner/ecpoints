import Selmer.Uniform

/-!
# Differencing the endpoint estimates on shrinking intervals

H is the height scale of the interval. The two counts x and y for the
fixed base field have main terms u and v, which can be rational
approximations to the two values of the logarithmic integral. The input
bounds are separate for each endpoint. The gap u−v need only be at least
H/L, where L may grow like a fixed power of log X. The estimates below
show that the actual count gap is positive, the higher-residue-degree
and deletion charge is absorbed, and both hypotheses of uniform_selection
follow. The analytic estimates on the four endpoints and on the main
term increment are external to Lean.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Selection.Model
open Fintype
open scoped Classical

/-- The fixed-field main term comparison and its two remainders. -/
structure Base (H S L x y : ℚ) : Prop where
  height : S^4 ≤ H
  main : ∃ u v : ℚ, H ≤ (u-v)*L ∧ |x-u| * S ≤ H ∧ |y-v| * S ≤ H

namespace Base
variable {H S L x y : ℚ}

/-- Both base-field remainders together cost at most half the main term. -/
theorem difference (h : Base H S L x y) (hl : 1 ≤ L) (hs : 4*L ≤ S) :
    H ≤ 2 * L * (x-y) := by
  obtain ⟨u,v,hinc,hx,hy⟩ := h.main
  have h1 := (mul_le_mul_of_nonneg_left hs (abs_nonneg (x-u))).trans hx
  have h2 := (mul_le_mul_of_nonneg_left hs (abs_nonneg (y-v))).trans hy
  have hu := mul_le_mul_of_nonneg_right (neg_le_abs (x-u)) (zero_le_one.trans hl)
  have hv := mul_le_mul_of_nonneg_right (le_abs_self (y-v)) (zero_le_one.trans hl)
  linarith only [h1,h2,hu,hv,hinc]

/-- No positivity of the actual increment is assumed. -/
theorem grows (h : Base H S L x y) (hl : 1 ≤ L) (hs : 4*L ≤ S) :
    S ≤ x-y ∧ y < x := by
  have hs' : 1 ≤ S := by linarith
  have ht : 2*L*S ≤ S^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h4 : S^2 ≤ S^4 := pow_le_pow_right₀ hs' (by decide)
  have hg := le_of_mul_le_mul_left (ht.trans (h4.trans
    (h.height.trans (h.difference hl hs)))) (by linarith)
  exact ⟨hg,by linarith⟩

/-- A charge of at most sqrt(H) times L is small at this height. -/
theorem absorb (h : Base H S L x y) (hl : 1 ≤ L) (hs : 4*L ≤ S)
    {z : ℚ} (hz : z^2 ≤ H * L^2) : z * S ≤ H := by
  have hH : 0 ≤ H := le_trans (by positivity) h.height
  have hs' : 0 ≤ S := by linarith
  have hL : L^2 ≤ S^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have hLS : L^2 * S^2 ≤ H := by
    apply le_trans (mul_le_mul_of_nonneg_right hL (sq_nonneg _))
    rw [← pow_add]
    exact h.height
  have hsum : (z*S)*(z*S) ≤ H*H := by
    calc
      _ = z^2 * S^2 := by ring
      _ ≤ H * L^2 * S^2 := mul_le_mul_of_nonneg_right hz (sq_nonneg _)
      _ ≤ H * H := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hLS hH
  by_contra! hn
  exact (not_lt_of_ge hsum) (mul_self_lt_mul_self hH hn)
end Base

/-- Bounds on the unnormalized interval data. The last two scalar
remainders apply to raw counts before conditioning. -/
structure Increments (I : Interval) (H S L : ℚ) : Prop where
  base : Base H S L I.hi I.lo
  upper : I.upper * S ≤ H
  lower : I.lower * S ≤ H
  omitted : I.loss^2 ≤ H * L^2

namespace Increments
variable {H S L : ℚ} {I : Interval}

theorem bounds (h : Increments I H S L) (hl : 1 ≤ L) (hs : 4*L ≤ S) :
    S ≤ I.hi - I.lo ∧ I.error ≤ 8 * L / S := by
  obtain ⟨hg,hp⟩ := h.base.grows hl hs
  refine ⟨hg,?_⟩
  rw [Interval.error, div_le_div_iff₀ (sub_pos.mpr hp) (by linarith)]
  have hz := h.base.absorb hl hs h.omitted
  have hd := h.base.difference hl hs
  have hH : 0 ≤ H := le_trans (by positivity) h.base.height
  linarith only [hd,hH,h.upper,h.lower,hz]

theorem eventually_bounds {m : ℕ} (hm : 0 < m) (d c : ℕ) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ (I : Interval) (H : ℚ),
      Increments I H (Rates.scale m T) (Rates.loss d c T) →
      Rates.scale m T ≤ I.hi - I.lo ∧
      I.error ≤ Rates.loss d (c+3) T / Rates.scale m T := by
  obtain ⟨N,hN⟩ := Rates.dominates hm d c 1 0 4
  refine ⟨N+1, ?_⟩
  intro T hT i Z h
  have hS := hN T (by omega) 0 (Nat.zero_le _)
  rw [pow_zero, mul_one] at hS
  have ht : 1 ≤ (T : ℚ)^2 := one_le_pow₀ (Nat.one_le_cast.mpr (by omega))
  have hL : 1 ≤ Rates.loss d c T := one_le_pow₀ (by norm_num)
  have hs := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) ht)
    (zero_le_one.trans hL)).trans hS.le
  rw [show Rates.loss d (c+3) T = 8 * Rates.loss d c T by
    unfold Rates.loss
    rw [← Nat.add_assoc, pow_add _ _ 3]
    ring]
  exact h.bounds hL hs

end Increments

universe uG uM uA uB

/-- Selection on feasible conditions with shrinking-interval losses derived
from the separate endpoint bounds. -/
theorem selection_from_increments {m D Q : ℕ} (hm : 0 < m) (hD : 0 < D) (hQ : 0 < Q)
    (d c b₀ l : ℕ) {ε K : ℚ} (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀,
      ∀ {G : Type uG} {M : Type uM} {A : Type uA} {B : Type uB} {p k : ℕ}
        [Fintype G] [Fintype M] [Fintype A] [Fintype B] [DecidableEq B]
        [Group G] [Group M] [NeZero p]
        (L : Model G M A B p k) (I : Interval) (H : ℚ) (μ ν : G → ℚ)
        (a : Vec B p k) (W : A → Prop),
      card B ≤ T^2 + b₀ → card M ≤ D → p^k ≤ Q → Function.Surjective L.cl →
      (∀ g, 0 ≤ μ g ∧ μ g ≤ ν g) → L.Raw I μ → L.Raw I ν →
      Increments I H (Rates.scale m T) (Rates.loss d c T) →
      (∃ g, L.condition a W g) →
      0 < L.den ν a W ∧
      K * Rates.loss l 0 T < (I.hi - I.lo) * L.den ν a W ∧
      (∀ f : A → ℚ, (∀ x, |f x| ≤ 1) →
        (T : ℚ)^2 * |L.frac μ ν a W f - L.frac (uniform G) (uniform G) a W f| < ε) ∧
      (∀ E : A → Prop, (∃ g, L.condition a (fun x => W x ∧ E x) g) →
        1 / (2 * (D : ℚ)) < L.frac μ ν a W (hit E)) := by
  obtain ⟨N,hN⟩ := Increments.eventually_bounds hm d c
  obtain ⟨J,hJ⟩ := uniform_selection.{uG,uM,uA,uB} hm hD hQ d (c+3) b₀ l hε hK
  refine ⟨N+J, ?_⟩
  intro T hT G M A B p k _ _ _ _ _ _ _ _ L I H μ ν a W hb hdeg hq hcl hw hμ hν hi ha
  obtain ⟨hs,he⟩ := hN T (by omega) I H hi
  exact hJ T (by omega) L I μ ν a W hb hdeg hq hcl hw hμ hν hs he ha

end Selmer.Selection.Model

#print axioms Selmer.Selection.Model.Base.difference
#print axioms Selmer.Selection.Model.Base.grows
#print axioms Selmer.Selection.Model.Base.absorb
#print axioms Selmer.Selection.Model.Increments.bounds
#print axioms Selmer.Selection.Model.Increments.eventually_bounds
#print axioms Selmer.Selection.Model.selection_from_increments
