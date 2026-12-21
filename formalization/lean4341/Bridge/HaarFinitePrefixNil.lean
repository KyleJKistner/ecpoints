import Bridge.HaarFinitePrefixBasic

/-!
# Nilpotence and units in the old prefix ring

A product of n elements in the augmentation ideal kills any monomial
already of degree greater than e minus n. A repeated variable vanishes
immediately. A new one increases the degree.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7500

namespace ECPoints.Conductor.HaarFinite.ReadRing

open scoped Classical

variable (K Q : Type) [CommRing K] (e : ℕ)
local notation "C₀" => Poly K Q e
local notation "t" => variableAt K Q e
local notation "β" => base K Q e
local notation "m" => maximal K Q e

theorem monomial_mem (T : Finset Q) :
    (∏ i ∈ T, (t) i) ∈ (m) ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ' (m) T.card]
    exact Ideal.mul_mem_mul ((mem_maximal K Q e _).mpr (augmentation_variable K Q e i)) ih

theorem monomial_kills (n : ℕ) (T : Finset Q) (ht : e < T.card + n)
    (x : C₀) (hx : x ∈ (m) ^ n) : (∏ i ∈ T, (t) i) * x = 0 := by
  induction n generalizing T x with
  | zero =>
    rw [Nat.add_zero] at ht
    rw [high K Q e T ht, zero_mul]
  | succ n ih =>
    rw [pow_succ (m) n] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro y hy z hz
      rw [maximal_eq] at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        by_cases hi : i ∈ T
        · rw [← Finset.mul_prod_erase _ _ hi]
          calc
            _ = ((t) i * (t) i) * ((∏ a ∈ T.erase i, (t) a) * y) := by ac_rfl
            _ = 0 := by rw [square, zero_mul]
        · rw [mul_comm y, ← mul_assoc, mul_comm _ ((t) i), ← Finset.prod_insert hi]
          exact ih (insert i T) (by rw [Finset.card_insert_of_notMem hi]; omega) y hy
      | zero => rw [mul_zero, mul_zero]
      | add a b _ _ ha hb => rw [mul_add, mul_add, ha, hb, add_zero]
      | smul a b _ hb =>
        rw [smul_eq_mul]
        calc
          _ = a * ((∏ i ∈ T, (t) i) * (y * b)) := by ac_rfl
          _ = 0 := by rw [hb, mul_zero]
    · intro a b ha hb
      rw [mul_add, ha, hb, add_zero]

theorem nilpotent : (m) ^ (e + 1) = ⊥ := by
  apply bot_unique
  intro a ha
  have h := monomial_kills K Q e (e + 1) ∅ (by simp) a ha
  simpa only [Finset.prod_empty, one_mul, Ideal.mem_bot] using h

theorem isNilpotent_of_mem (x : C₀) (hx : x ∈ (m)) : IsNilpotent x := by
  have hm : x ^ (e + 1) ∈ (m) ^ (e + 1) := Ideal.pow_mem_pow hx _
  rw [nilpotent, Ideal.mem_bot] at hm
  exact ⟨e + 1, hm⟩

theorem units {F : Type} [Field F] (x : Poly F Q e) (hx : augmentation F Q e x ≠ 0) :
    IsUnit x := by
  let y := base F Q e ((augmentation F Q e x)⁻¹)
  have hm : 1 - x * y ∈ maximal F Q e := by
    unfold y
    rw [mem_maximal, map_sub, map_one, map_mul,
      augmentation_base, mul_inv_cancel₀ hx, sub_self]
  have hu := (isNilpotent_of_mem F Q e _ hm).isUnit_one_sub
  rw [sub_sub_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

end ECPoints.Conductor.HaarFinite.ReadRing

#print axioms ECPoints.Conductor.HaarFinite.ReadRing.monomial_mem
#print axioms ECPoints.Conductor.HaarFinite.ReadRing.nilpotent
#print axioms ECPoints.Conductor.HaarFinite.ReadRing.units
