import Selmer.Sampling
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic

/-!
# Uniform rates after conditioning

Here T is the integral ceiling of log log X. The external analytic inputs are
a raw interval mass of at least 2^(2^⌊T/m⌋) and per-class discrepancy at most
2^(d T + c) / 2^(2^⌊T/m⌋), after interval normalization. The factor 2^(d T + c)
can absorb any fixed power of log X. A sufficiently large fixed m accommodates
any fixed positive exponent in the stretched exponential error.

We prove the uniform epsilon statement with T² loss, including the division by
a feasible group mass, and a lower bound beating any fixed power of log X.
No continuity, logarithm, prime ideal theorem or Chebotarev estimate is
postulated in Lean. The quantitative input inequalities are hypotheses.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Rates

def scale (m T : ℕ) : ℚ := 2 ^ (2 ^ (T / m) : ℕ)
def loss (d c T : ℕ) : ℚ := 2 ^ (d * T + c)

theorem scale_pos (m T : ℕ) : 0 < scale m T := by unfold scale; positivity
theorem loss_pos (d c T : ℕ) : 0 < loss d c T := by unfold loss; positivity

/-- A concrete cutoff even if the exponent supplied by the analytic
theorem is small. -/
theorem cubic {m T : ℕ} (hm : 0 < m) (hT : 6 * m * (6 * m) ≤ T) :
    T^3 ≤ 2^(T/m) := by
  let j := T / (6*m)
  have h6 : 0 < 6*m := by positivity
  have hj : 6*m ≤ j := (Nat.le_div_iff_mul_le h6).mpr hT
  have ht : T ≤ 2^j * 2^j :=
    (Nat.lt_mul_div_succ T h6).le.trans
      (Nat.mul_le_mul (hj.trans Nat.lt_two_pow_self.le) Nat.lt_two_pow_self)
  have he : (j+j)*3 ≤ T/m := by
    rw [Nat.le_div_iff_mul_le hm, show (j+j)*3*m = j*(6*m) by ring]
    exact Nat.div_mul_le_self T (6*m)
  rw [← pow_add] at ht
  apply (Nat.pow_le_pow_left ht 3).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) he

theorem quadratic {m T A B : ℕ} (hm : 0 < m) (hT : 6 * m * (6 * m) ≤ T)
    (h : A + B < T) : (2 : ℚ) ^ (A*T^2+B) < scale m T := by
  have hp : 0 < T := by omega
  have h2 : 0 < T^2 := by positivity
  apply pow_lt_pow_right₀ (by norm_num)
  apply lt_of_lt_of_le _ (cubic hm hT)
  calc
    _ ≤ (A+B)*T^2 := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right B h2) _
    _ < T*T^2 := Nat.mul_lt_mul_of_pos_right h h2
    _ = _ := by ring

private lemma coarse (q : ℚ) : q ≤ 2 ^ q.num.natAbs := by
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hn : (q.num : ℚ) ≤ q.num.natAbs := by
    rw [← Int.cast_natCast]
    exact Int.cast_le.mpr Int.le_natAbs
  have hh : (q.num.natAbs : ℚ) < 2 ^ q.num.natAbs :=
    by exact_mod_cast (Nat.lt_two_pow_self (n := q.num.natAbs))
  conv_lhs => rw [← q.num_div_den]
  apply (div_le_iff₀ (Nat.cast_pos.mpr q.den_pos)).mpr
  exact (hn.trans hh.le).trans (le_mul_of_one_le_right (by positivity) hd)

theorem dominates {m : ℕ} (hm : 0 < m) (d c Q b₀ : ℕ) (K : ℚ) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ b ≤ T^2 + b₀,
      K * (T : ℚ)^2 * loss d c T * (Q : ℚ)^b < scale m T := by
  let A := 1+d+Q
  let B := K.num.natAbs+c+Q*b₀
  refine ⟨6*m*(6*m) + (A + B + 1), ?_⟩
  intro T hT b hb
  have ht : T ≤ T^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hz : (T : ℚ)^2 ≤ 2^(T^2) := by exact_mod_cast (Nat.lt_two_pow_self (n := T^2)).le
  have hq : (Q : ℚ) ≤ 2^Q := by exact_mod_cast (Nat.lt_two_pow_self (n := Q)).le
  apply lt_of_le_of_lt _ (quadratic (m := m) (T := T) (A := A) (B := B) hm
    (by omega) (by omega))
  calc
    _ ≤ 2 ^ K.num.natAbs * 2^(T^2) * loss d c T * ((2 : ℚ)^Q)^b := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hq b) (by positivity) (by
        have := loss_pos d c T
        positivity)
      apply mul_le_mul_of_nonneg_right _ (loss_pos d c T).le
      exact mul_le_mul (coarse K) hz (by positivity) (by positivity)
    _ ≤ _ := by
      unfold loss
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      calc
        _ ≤ K.num.natAbs + T^2 + (d*T^2+c) + Q*(T^2+b₀) := by
          exact Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right
            (Nat.mul_le_mul_left _ ht) _) _) (Nat.mul_le_mul_left _ hb)
        _ = _ := by unfold A B; ring

/-- The cutoff is chosen before the number b of local coordinates, the
number s of scalar class labels and the mass w of the feasible condition. -/
theorem vanishes {m D Q : ℕ} (hm : 0 < m) (hD : 0 < D) (hQ : 0 < Q)
    (d c b₀ L : ℕ) {ε : ℚ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ b ≤ T^2 + b₀, ∀ s ≤ L, ∀ w : ℚ,
      1 / ((D : ℚ) * (Q : ℚ)^b) ≤ w →
      2 * (s * (loss d c T / scale m T)) < w ∧
      (T : ℚ)^2 * (2 * (s * (loss d c T / scale m T)) / w) < ε := by
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  obtain ⟨N,hN⟩ := dominates hm d c Q b₀ (2 * L * D / δ)
  refine ⟨N+1, ?_⟩
  intro T hT b hb s hs w hw
  have h := hN T (by omega) b hb
  have hS := scale_pos m T
  have hl := loss_pos d c T
  have hK : 0 < 1 / ((D : ℚ) * (Q : ℚ)^b) := one_div_pos.mpr (by positivity)
  have hw' := hK.trans_le hw
  have hs' := div_pos hl hS
  have hvan : (T : ℚ)^2 * (2 * (s * (loss d c T / scale m T)) / w) < δ := by
    calc
      _ ≤ (T : ℚ)^2 * (2 * (L * (loss d c T / scale m T)) /
            (1 / ((D : ℚ) * (Q : ℚ)^b))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div₀ (by positivity) _ hK hw
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (hs'.le)) (by norm_num)
      _ < _ := by
        rw [div_div_eq_mul_div, div_one, ← mul_div_assoc, ← mul_div_assoc,
          div_mul_eq_mul_div, ← mul_div_assoc, div_lt_iff₀ hS]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hδ] at h
        linarith only [h]
  have ht : 1 ≤ (T : ℚ)^2 := one_le_pow₀ (Nat.one_le_cast.mpr (by omega))
  refine ⟨?_, hvan.trans_le (min_le_left _ _)⟩
  have hsmall := ((le_mul_of_one_le_left (div_nonneg (by positivity) hw'.le) ht).trans_lt hvan).trans_le
    (min_le_right _ _)
  rw [div_lt_iff₀ hw', one_mul] at hsmall
  exact hsmall

/-- Given the lower bound for the interval count n, the surviving number
n*y beats K times any fixed dyadic exponential in T. -/
theorem abundant {m D Q : ℕ} (hm : 0 < m) (hD : 0 < D) (hQ : 0 < Q)
    (l b₀ : ℕ) {K : ℚ} (hK : 0 ≤ K) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ b ≤ T^2 + b₀, ∀ n y : ℚ,
      scale m T ≤ n → 1 / ((D : ℚ) * (Q : ℚ)^b) ≤ 2*y →
      K * loss l 0 T < n*y := by
  obtain ⟨N,hN⟩ := dominates hm l 0 Q b₀ (2 * K * D)
  refine ⟨N+1, ?_⟩
  intro T hT b hb n y hn hy
  have h := (hN T (by omega) b hb).trans_le hn
  have hn' := (scale_pos m T).trans_le hn
  have ht : 1 ≤ (T : ℚ)^2 := one_le_pow₀ (Nat.one_le_cast.mpr (by omega))
  have hl := loss_pos l 0 T
  have hsmall : 2 * K * D * loss l 0 T * (Q : ℚ)^b < n := by
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) ht) hl.le) (by positivity)) h
  have hcount : 2 * (K * loss l 0 T) < n * (1 / ((D : ℚ) * (Q : ℚ)^b)) := by
    rw [← mul_div_assoc, mul_one, lt_div_iff₀ (by positivity)]
    linarith only [hsmall]
  linarith only [hcount.trans_le (mul_le_mul_of_nonneg_left hy hn'.le)]


universe uG uA uC uU uY
open Selmer.Sampling

/-- Both quantitative conclusions for a single conditional mean. The same
cutoff works for all choices of finite spaces, probes, histories, feasible
conditions and bounded rational test functions below the stated budgets.
The numerator may give zero weight at previously exposed primes. -/
theorem uniform {m D Q : ℕ} (hm : 0 < m) (hD : 0 < D) (hQ : 0 < Q)
    (d c b₀ L l : ℕ) {ε K : ℚ} (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ b ≤ T^2 + b₀,
      ∀ {G : Type uG} {A : Type uA} {C : Type uC} {U : Type uU} {Y : Type uY}
        [Fintype G] [Fintype C] [Fintype U] [Nonempty U] (P : Tests G A C U Y)
        (μ m' ν : G → ℚ) (a : Y) (W : A → Prop) (f : A → ℚ)
        (n₁ n₀ r₁ r₀ z : ℚ),
      Fintype.card C ≤ L → (∀ g, 0 ≤ μ g ∧ μ g ≤ m' g) → (∀ x, |f x| ≤ 1) →
      (∀ u j, Endpoints (atom μ (P.q u) j) (atom ν (P.q u) j) n₁ n₀ r₁ r₀ z) →
      (∀ u j, Endpoints (atom m' (P.q u) j) (atom ν (P.q u) j) n₁ n₀ r₁ r₀ z) →
      scale m T ≤ n₁ - n₀ →
      (r₁ + r₀ + z)/(n₁ - n₀) ≤ loss d c T / scale m T →
      1 / ((D : ℚ) * (Q : ℚ)^b) ≤ P.sumOn ν a W (fun _ => 1) →
      0 < P.sumOn m' a W (fun _ => 1) ∧
      K * loss l 0 T < (n₁ - n₀) * P.sumOn m' a W (fun _ => 1) ∧
      (T : ℚ)^2 * |P.sumOn μ a W f / P.sumOn m' a W (fun _ => 1) -
        P.sumOn ν a W f / P.sumOn ν a W (fun _ => 1)| < ε := by
  obtain ⟨N₁,h₁⟩ := vanishes hm hD hQ d c b₀ L hε
  obtain ⟨N₂,h₂⟩ := abundant hm hD hQ l b₀ hK
  refine ⟨N₁+N₂, ?_⟩
  intro T hT b hb G A C U Y _ _ _ _ P μ m' ν a W f n₁ n₀ r₁ r₀ z hC hm' hf hn hd hscale he hw
  obtain ⟨ha,hbnd⟩ := h₁ T (by omega) b hb _ hC _ hw
  have hx := fun u j => (hn u j).bound.trans he
  have hy := fun u j => (hd u j).bound.trans he
  have hy' := P.difference hy a W (fun _ => 1)
    (fun _ => by rw [abs_of_pos (zero_lt_one : (0 : ℚ) < 1)])
  have hw' := (one_div_pos.mpr (show 0 < (D : ℚ) * (Q : ℚ)^b by positivity)).trans_le hw
  obtain ⟨hpos,herr⟩ := P.conditional hm' hx hy a W f hf (by linarith only [ha,hw'])
  refine ⟨hpos, h₂ T (by omega) b hb _ _ hscale ?_,
    (mul_le_mul_of_nonneg_left herr (by positivity)).trans_lt hbnd⟩
  linarith only [ha,hw,abs_le.mp hy']

end Selmer.Rates

#print axioms Selmer.Rates.cubic
#print axioms Selmer.Rates.quadratic
#print axioms Selmer.Rates.dominates
#print axioms Selmer.Rates.vanishes
#print axioms Selmer.Rates.abundant
#print axioms Selmer.Rates.uniform
