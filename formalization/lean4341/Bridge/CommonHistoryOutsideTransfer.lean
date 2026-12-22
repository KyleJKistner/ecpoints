import Bridge.CommonHistoryOutsideCount

/-!
# Positive tests from omitted-prime to full conductor order
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7900

namespace ECPoints.Conductor.HaarFinite.Outside
open ECPoints.Statement ECPoints.PowerLocal Tame
open OAI.NumberTheory.RankCircuits.XL North
open Function Filter
open scoped Classical Topology

variable {G : Type} [CommGroup G] [Fintype G] {X : ℝ}
  (p : Nat.Primes) (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

variable (F : MarkedExt G → ℝ) (A : (GQ →* G) → ℝ)
  (nonneg : ∀ f : GQ →* G, IsLocallyConstant f → 0 ≤ A f)
  (dom : ∀ φ : MarkedExt G, F φ ≤ A φ.val)

include hp hG nonneg dom

theorem sum_le (X : ℝ) :
    (∑' φ : ↥(MarkedSpace G X), F φ.val) ≤ (∑' f : ↥(sample p T G X), A f.val) := by
  let : Fintype ↥(MarkedSpace G X) := (markedSpace_finite
    (Patching.marked_kw p hp hG) X).fintype
  let : Finite ↥(sample p T G X) := finite p T hp hG X
  let := Fintype.ofFinite ↥(sample p T G X)
  rw [tsum_fintype,tsum_fintype]
  let e := embed p T hp hG X
  calc
    _ ≤ ∑ φ : ↥(MarkedSpace G X), A (e φ).val := Finset.sum_le_sum (fun φ _ => dom _)
    _ = ∑ f ∈ Finset.univ.map e, A f.val := (Finset.sum_map Finset.univ e (fun f => A f.val)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun f _ _ => nonneg f.val (lc p T f))

/-- The comparison is one-sided and works for unbounded positive tests.
The excluded prime set stays fixed, and the source cutoff is X itself. -/
theorem transfer [Nontrivial G] {C : ℝ}
    (bound : ∀ᶠ X : ℝ in atTop,
      (∑' f : ↥(sample p T G X), A f.val) ≤ C * (Nat.card (sample p T G X) : ℝ)) :
    ∀ᶠ X : ℝ in atTop,
      uniformExpect (MarkedSpace G X) F ≤ max C 0 * overhead p T hG := by
  filter_upwards [bound,ratio p T hp hG,(marked_sieve G p hp hG).nonempty] with X hX hc ht
  let : Finite ↥(MarkedSpace G X) := (markedSpace_finite (Patching.marked_kw p hp hG) X).to_subtype
  let : Nonempty ↥(MarkedSpace G X) := ht.to_subtype
  have pos : 0 < (Nat.card (MarkedSpace G X) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  apply (div_le_iff₀ pos).mpr
  rw [mul_assoc]
  exact (sum_le p T hp hG F A nonneg dom X).trans
    (hX.trans (mul_le_mul (le_max_left _ _) hc (Nat.cast_nonneg _) (le_max_right _ _)))

#print axioms transfer

end ECPoints.Conductor.HaarFinite.Outside
