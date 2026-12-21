import Selmer.Increments

/-!
# Conditioning by actual mass

The number of evaluation coordinates need not bound the cost of
conditioning. If S is the large scale in the raw endpoint estimates
and w is the ideal mass of the condition, all that is required below
is that S*w dominate a smaller scale. In particular, it suffices for
the square of the order of the full group to be at most S.

The estimates still require the same raw bounds for the scalar
quotients. The results concern the selection step alone.
-/

set_option autoImplicit false
noncomputable section

namespace Selmer.Rates

/-- The smaller scale squared fits inside the larger scale once T ≥ 2m. -/
theorem square_scale {m T : ℕ} (hm : 0 < m) (hT : 2*m ≤ T) :
    scale (2*m) T ^ 2 ≤ scale m T := by
  let j := T / (2*m)
  have hj : 1 ≤ j := (Nat.le_div_iff_mul_le (by positivity : 0 < 2*m)).mpr (by simpa)
  have hx : j*2 ≤ T/m := by
    rw [Nat.le_div_iff_mul_le hm, Nat.mul_assoc]
    exact Nat.div_mul_le_self T (2*m)
  have he : j+1 ≤ T/m := by omega
  unfold scale
  rw [← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  exact Nat.pow_le_pow_right (by decide : 0 < 2) he

/-- The relative error for a condition of mass w is small when S*w
is large. -/
theorem relative_budget {S R w E : ℚ} (hS : 0 < S) (hR : 0 < R) (hE : 0 ≤ E)
    (h : R ≤ S*w) : E/S ≤ w*(E/R) := by
  rw [← mul_div_assoc, div_le_div_iff₀ hS hR]
  linarith only [mul_le_mul_of_nonneg_left h hE]

end Selmer.Rates

namespace Selmer.Selection.Model

open Fintype
open scoped Classical
universe uG uM uA uB

section Floor

variable {G M A B : Type*} {p k : ℕ} [Fintype G] [Fintype B] [DecidableEq B]
  [Group G] [Group M] [NeZero p] (L : Model G M A B p k)

theorem order_floor (a : Vec B p k) (W : A → Prop)
    (ha : ∃ g, L.condition a W g) :
    1 / (card G : ℚ) ≤ L.den (uniform G) a W := by
  obtain ⟨g,hg⟩ := ha
  rw [L.count_den]
  exact div_le_div_of_nonneg_right
    (Nat.one_le_cast.mpr (card_pos_iff.mpr ⟨⟨g,hg⟩⟩)) (by positivity)

theorem mass_of_order (a : Vec B p k) (W : A → Prop)
    (ha : ∃ g, L.condition a W g) {S R : ℚ} (hR : 0 < R)
    (hr : R^2 ≤ S) (hs : (card G : ℚ)^2 ≤ S) :
    R ≤ S * L.den (uniform G) a W := by
  have hg : 0 < (card G : ℚ) := Nat.cast_pos.mpr card_pos
  have hS : 0 ≤ S := (sq_nonneg _).trans hs
  apply le_trans _ (mul_le_mul_of_nonneg_left (L.order_floor a W ha) hS)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ hg]
  rcases le_total R (card G : ℚ) with h | h
  · rw [sq] at hs
    exact (mul_le_mul_of_nonneg_right h hg.le).trans hs
  · rw [sq] at hr
    exact (mul_le_mul_of_nonneg_left h hR.le).trans hr

end Floor

/-- Uniform selection whenever the actual group mass leaves a full
smaller scale of slack. All four finite types, including B, may vary
after the cutoff. -/
theorem selection_by_mass {m r D : ℕ} (hm : 0 < m) (hr : 0 < r) (hD : 0 < D)
    (Q d c l : ℕ) {ε K : ℚ} (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀,
      ∀ {G : Type uG} {M : Type uM} {A : Type uA} {B : Type uB} {p k : ℕ}
        [Fintype G] [Fintype M] [Fintype A] [Fintype B] [DecidableEq B]
        [Group G] [Group M] [NeZero p]
        (L : Model G M A B p k) (I : Interval) (H : ℚ) (μ ν : G → ℚ)
        (a : Vec B p k) (W : A → Prop),
      card M ≤ D → p^k ≤ Q → Function.Surjective L.cl →
      (∀ g, 0 ≤ μ g ∧ μ g ≤ ν g) → L.Raw I μ → L.Raw I ν →
      Increments I H (Rates.scale m T) (Rates.loss d c T) →
      Rates.scale r T ≤ Rates.scale m T * L.den (uniform G) a W →
      0 < L.den ν a W ∧
      K * Rates.loss l 0 T < (I.hi - I.lo) * L.den ν a W ∧
      (∀ f : A → ℚ, (∀ x, |f x| ≤ 1) →
        (T : ℚ)^2 * |L.frac μ ν a W f - L.frac (uniform G) (uniform G) a W f| < ε) ∧
      (∀ E : A → Prop, (∃ g, L.condition a (fun x => W x ∧ E x) g) →
        1 / (2 * (D : ℚ)) < L.frac μ ν a W (hit E)) := by
  let δ := min ε (1 / (2 * (D : ℚ)))
  have hδ : 0 < δ := lt_min hε (one_div_pos.mpr (by positivity))
  obtain ⟨N,hN⟩ := Increments.eventually_bounds hm d c
  obtain ⟨J,hJ⟩ := Rates.vanishes hr Nat.one_pos Nat.one_pos d (c+3) 0 (D*Q) hδ
  obtain ⟨P,hP⟩ := Rates.abundant hr Nat.one_pos Nat.one_pos l 0 hK
  refine ⟨N+J+P+1, ?_⟩
  intro T hT G M A B p k _ _ _ _ _ _ _ _ L I H μ ν a W hdeg hq hcl hμ hx hy hi hmass
  obtain ⟨hs,he⟩ := hN T (by omega) I H hi
  let w := L.den (uniform G) a W
  let e := Rates.loss d (c+3) T / Rates.scale r T
  let s := card (A × ZMod (p^k))
  have hc : s ≤ D * Q := by
    unfold s
    rw [card_prod, ZMod.card]
    exact Nat.mul_le_mul ((card_le_of_surjective L.cl hcl).trans hdeg) hq
  have hw : 0 < w := pos_of_mul_pos_right ((Rates.scale_pos r T).trans_le hmass)
    (Rates.scale_pos m T).le
  have hb : I.error ≤ w*e := he.trans
    (Rates.relative_budget (Rates.scale_pos _ T) (Rates.scale_pos _ T)
      (Rates.loss_pos _ _ T).le hmass)
  have hn := fun u j => (hx u j).bound.trans hb
  have hd := fun u j => (hy u j).bound.trans hb
  obtain ⟨ha,hbnd⟩ := hJ T (by omega) 0 (Nat.zero_le _) s hc 1 (by norm_num)
  rw [div_one] at hbnd
  have hsmall : 2*(s*(w*e)) < w := by
    change 2*((s : ℚ)*e) < 1 at ha
    linarith only [mul_lt_mul_of_pos_left ha hw]
  have hy' : |L.den ν a W - w| ≤ s * (w*e) := L.tests.difference hd a W (fun _ => 1)
    (fun _ => by rw [abs_of_pos (zero_lt_one : (0 : ℚ) < 1)])
  have hhalf : w < 2 * L.den ν a W := by linarith only [hsmall, abs_le.mp hy']
  have hraw := hmass.trans (mul_le_mul_of_nonneg_right hs hw.le)
  have hcount := hP T (by omega) 0 (Nat.zero_le _) _ (1/2) hraw (by norm_num)
  have htest (f : A → ℚ) (hf : ∀ x, |f x| ≤ 1) :
      (T : ℚ)^2 * |L.frac μ ν a W f - L.frac (uniform G) (uniform G) a W f| < δ := by
    have hsmall' : (s : ℚ) * (w * e) < w := by linarith only [hw,hsmall]
    have hbound := (L.tests.conditional hμ hn hd a W f hf hsmall').2
    have heq : 2 * (s * (w * e)) / w = 2 * (s * e) := by
      rw [div_eq_iff hw.ne']
      ring
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbound (sq_nonneg _))
    change (T : ℚ)^2 * (2 * (s * (w * e)) / w) < δ
    rw [heq]
    exact hbnd
  refine ⟨by linarith only [hw,hhalf], ?_, fun f hf => (htest f hf).trans_le
    (min_le_left _ _), ?_⟩
  · linarith only [hcount, mul_lt_mul_of_pos_left hhalf (sub_pos.mpr I.grows)]
  · intro E hE
    have hyes := L.prob a W E hdeg hE
    have ht : 1 ≤ (T : ℚ)^2 := one_le_pow₀ (Nat.one_le_cast.mpr (by omega))
    have hj := ((le_mul_of_one_le_left (abs_nonneg _) ht).trans_lt
      (htest (hit E) (hit_bound E))).trans_le (min_le_right _ _)
    have hsum : 2 * (1 / (2 * (D : ℚ))) = 1 / D := by
      rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℚ) ≠ 0)]
    linarith only [hyes, (abs_lt.mp hj).1, hsum]

/-- Uniform selection under a size bound for the actual group of the
compositum. No bound on the number of coordinate labels is imposed.
The unconditioned scalar endpoint and support inputs are unchanged. -/
theorem selection_large {m D : ℕ} (hm : 0 < m) (hD : 0 < D)
    (Q d c l : ℕ) {ε K : ℚ} (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀,
      ∀ {G : Type uG} {M : Type uM} {A : Type uA} {B : Type uB} {p k : ℕ}
        [Fintype G] [Fintype M] [Fintype A] [Fintype B] [DecidableEq B]
        [Group G] [Group M] [NeZero p]
        (L : Model G M A B p k) (I : Interval) (H : ℚ) (μ ν : G → ℚ)
        (a : Vec B p k) (W : A → Prop),
      (card G : ℚ)^2 ≤ Rates.scale m T → card M ≤ D → p^k ≤ Q → Function.Surjective L.cl →
      (∀ g, 0 ≤ μ g ∧ μ g ≤ ν g) → L.Raw I μ → L.Raw I ν →
      Increments I H (Rates.scale m T) (Rates.loss d c T) →
      (∃ g, L.condition a W g) →
      0 < L.den ν a W ∧
      K * Rates.loss l 0 T < (I.hi - I.lo) * L.den ν a W ∧
      (∀ f : A → ℚ, (∀ x, |f x| ≤ 1) →
        (T : ℚ)^2 * |L.frac μ ν a W f - L.frac (uniform G) (uniform G) a W f| < ε) ∧
      (∀ E : A → Prop, (∃ g, L.condition a (fun x => W x ∧ E x) g) →
        1 / (2 * (D : ℚ)) < L.frac μ ν a W (hit E)) := by
  obtain ⟨N,hN⟩ := selection_by_mass.{uG,uM,uA,uB} hm
    (by positivity : 0 < 2*m) hD Q d c l hε hK
  refine ⟨N + 2*m, ?_⟩
  intro T hT G M A B p k _ _ _ _ _ _ _ _ L I H μ ν a W hg hdeg hq hcl hμ hx hy hi ha
  apply hN T (by omega) L I H μ ν a W hdeg hq hcl hμ hx hy hi
  exact L.mass_of_order a W ha (Rates.scale_pos _ _) (Rates.square_scale hm (by omega)) hg

end Selmer.Selection.Model

#print axioms Selmer.Rates.square_scale
#print axioms Selmer.Rates.relative_budget
#print axioms Selmer.Selection.Model.order_floor
#print axioms Selmer.Selection.Model.mass_of_order
#print axioms Selmer.Selection.Model.selection_by_mass
#print axioms Selmer.Selection.Model.selection_large
