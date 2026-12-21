import Selmer.Support
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# From the archive's cumulative count to dyadic windows

The exponent is exactly 1/(12D). A single constant also handles
windows below the starting height of the cumulative estimate.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6000

namespace ECPoints.Exclusion
open Selmer.Support
open scoped Classical
variable {U : Type*} {good : ℕ → Prop} (F : BadFields U good)

theorem rad_sqfree {s : Finset ℕ} (hs : Admissible good s) : Squarefree (rad s) := by
  induction s using Finset.induction_on with
  | empty => simp [rad]
  | @insert q s hq ih =>
    have hp := Nat.prime_iff.mpr (hs q (Finset.mem_insert_self _ _)).1
    have ht := hs.subset (Finset.subset_insert q s)
    have hc : q.Coprime (rad s) := by
      rw [hp.coprime_iff_not_dvd]
      intro hd
      have hq' := (Nat.mem_primeFactors_of_ne_zero ht.pos.ne').mpr ⟨hp,hd⟩
      unfold rad at hq'
      rw [Nat.primeFactors_prod (fun r hr => Nat.prime_iff.mpr (ht r hr).1)] at hq'
      exact hq hq'
    rw [show rad (insert q s) = q * rad s by simp [rad,hq],Nat.squarefree_mul hc]
    exact ⟨hp.squarefree,ih ht⟩

abbrev Index := {u : U // F.bad u ∧ 1 ≤ F.disc u}

def floorSize : ℕ := edge F.D F.start
def cap (Y : ℝ) := ⌈2 * Y⌉₊ + floorSize F
def allowance : ℝ := 3 + (floorSize F : ℝ)

theorem envelope (Y : ℝ) : ∃ S : Finset U,
    (S.card : ℚ) ^ (12 * F.D) ≤ F.K ^ (12 * F.D) * cap F Y ∧
      ∀ u, F.bad u → F.disc u < cap F Y → u ∈ S :=
  F.sparse (cap F Y) (Nat.le_add_left _ _)

def window (Y : ℝ) : Finset (Index F) :=
  (((envelope F Y).choose).subtype (fun u => F.bad u ∧ 1 ≤ F.disc u)).filter
    (fun u => Y ≤ F.disc u.val ∧ (F.disc u.val : ℝ) < 2*Y)

theorem mem_window (Y : ℝ) (u : Index F) :
    u ∈ window F Y ↔ Y ≤ F.disc u.val ∧ (F.disc u.val : ℝ) < 2*Y := by
  rw [window,Finset.mem_filter,Finset.mem_subtype]
  refine and_iff_right_of_imp fun h => ?_
  apply (envelope F Y).choose_spec.2 _ u.property.1
  exact lt_of_lt_of_le (Nat.lt_ceil.mpr h.2) (Nat.le_add_right _ _)

theorem allowance_ge : 1 ≤ allowance F := by
  unfold allowance
  linarith only [Nat.cast_nonneg (α := ℝ) (floorSize F)]

theorem cap_le (Y : ℝ) (hY : 1 ≤ Y) : (cap F Y : ℝ) ≤ allowance F * Y := by
  unfold cap allowance
  rw [Nat.cast_add]
  have hu := Nat.ceil_lt_add_one (show 0 ≤ 2 * Y by linarith only [hY])
  have hm := mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg (α := ℝ) (floorSize F))
  linarith only [hu,hm,hY]

theorem card_window (Y : ℝ) (hY : 1 ≤ Y) :
    ((window F Y).card : ℝ) ≤ (F.K : ℝ) * allowance F * Y ^ (1 / (12 * (F.D : ℝ))) := by
  have hd := F.degree_pos
  have hn : 12 * F.D ≠ 0 := by omega
  have hk : (0 : ℝ) ≤ F.K := by exact_mod_cast F.count_nonneg
  have ha := allowance_ge F
  have hy := zero_le_one.trans hY
  have small : (window F Y).card ≤ (envelope F Y).choose.card := by
    unfold window
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_subtype]
    exact Finset.card_filter_le _ _
  apply le_of_pow_le_pow_left₀ hn (by have := zero_le_one.trans ha; positivity)
  have sparse := (envelope F Y).choose_spec.1
  have h : ((window F Y).card : ℚ) ^ (12 * F.D) ≤ F.K ^ (12 * F.D) * cap F Y :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr small) _).trans sparse
  have hh := (Rat.cast_le (K := ℝ)).mpr h
  simp only [Rat.cast_pow,Rat.cast_natCast,Rat.cast_mul] at hh
  refine hh.trans ?_
  rw [mul_pow,mul_pow,show 1 / (12 * (F.D : ℝ)) = (↑(12 * F.D : ℕ) : ℝ)⁻¹ by
    rw [one_div,Nat.cast_mul,Nat.cast_ofNat],Real.rpow_inv_natCast_pow hy hn,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((cap_le F Y hY).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ ha hn) hy)) (pow_nonneg hk _)

end ECPoints.Exclusion

#print axioms ECPoints.Exclusion.card_window
