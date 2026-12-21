import Bridge.PowerScreen

/-!
# From two unconditional frequency estimates to residual contraction

At a width-one position, compare the frequency of an effective prime
and the frequency that it is effective and both localizations vanish.
Errors at most one eighty-first of the nominal activity suffice even
for p = 3. Neither estimate conditions on future survival.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Drift
open Selmer.Drift
open scoped Classical

variable {Ω : Type*} (u d z : Finset Ω) (dis : Disjoint u d)

theorem active_up :
    share (u.disjUnion d dis) z * share u d = mass u / (mass u + mass d + mass z) := by
  unfold share
  rw [mass_union]
  by_cases hs : mass u + mass d = 0
  · have hu : mass u = 0 := by linarith [mass_nonneg u,mass_nonneg d]
    rw [hu,zero_div,zero_div,mul_zero]
  rw [mul_comm,div_mul_div_cancel₀ hs]

def lower (a : ℚ) := 80 / 81 * a

theorem exposure_test {a b L : ℚ} (hL : 0 < L) (ha : |a - L| ≤ L/81)
    (hb : a*b ≤ L/9 + L/81) : b ≤ 1/8 := by
  have l := (abs_le.mp ha).1
  apply le_of_mul_le_mul_left _ (by linarith only [hL,l] : 0 < a)
  linarith only [hb,l]

variable {r : Ω → ℕ} {good : Ω → Prop} {t : List ℚ} {h : ℕ}

theorem Exposure.of_frequencies (rest : Disjoint (u.disjUnion d dis) z)
    (L : ℚ) (hL : 0 < L) (ha : |share (u.disjUnion d dis) z - L| ≤ L/81)
    (hb : 2 ≤ h → mass u / (mass u + mass d + mass z) ≤ L/9 + L/81)
    (up : Exposure r good t (h+1) u) (down : Exposure r good t (h-1) d)
    (stay : Exposure r good t h z) :
    Exposure r good (lower L :: t) h ((u.disjUnion d dis).disjUnion z rest) := by
  refine .step dis rest ?_ ?_ ?_ up down stay
  · unfold lower
    linarith only [(abs_le.mp ha).1]
  · unfold lower
    linarith only [hL,(abs_le.mp ha).2]
  · intro hh
    exact exposure_test hL ha (by rw [active_up]; exact hb hh)

theorem valid_lower (ht : Valid t) : Valid (t.map lower) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨h₀,h₁⟩ := ht b hb
  unfold lower
  constructor <;> linarith

theorem lower_sum (t : List ℚ) : (t.map lower).sum = lower t.sum := by
  induction t with
  | nil => simp [lower]
  | cons a t ih =>
    rw [List.map_cons,List.sum_cons,ih,List.sum_cons]
    unfold lower
    ring

theorem Screened.of_frequency_budget {S : Finset Ω}
    (hv : Valid t) (hs : 100 * (h:ℚ) ≤ 44 * t.sum)
    (law : Exposure r good (t.map lower) h S) : Screened r good S := by
  refine .component (valid_lower hv) ?_ law
  rw [lower_sum,lower]
  push_cast only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat]
  have h' : 100 * (h : ℝ) ≤ 44 * (t.sum : ℝ) := by exact_mod_cast hs
  have h₀ := Nat.cast_nonneg (α := ℝ) h
  linarith only [h', h₀, mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h₀]

end ECPoints.Drift

#print axioms ECPoints.Drift.Exposure.of_frequencies
#print axioms ECPoints.Drift.Screened.of_frequency_budget
