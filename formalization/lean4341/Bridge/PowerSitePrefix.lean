import Bridge.PowerSiteShift

/-!
# Endpoint differences for the actual marked pairs

The lower endpoint is excluded and the upper endpoint is included.
Labels are full generators of the specified cyclic inertia subgroup.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000

namespace ECPoints.PowerLocal.Box.Silent
open ECPoints.Statement ECPoints.Conductor ECPoints.Conductor.HaarFinite
open ECPoints.Conductor.HaarFinite.Tame ECPoints.PowerLocal.Replacement
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical Topology
variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet}
  {Y X : ℝ} {x : Sample G S Y} {w : Nat.Primes → ℕ} {C : Subgroup G}
  (A : Silent X x w C)

def markedBelow (S : PrimeSet) (C : Subgroup G) (t : ℝ) : Finset (Nat.Primes × G) :=
  ((((Finset.range (⌊t⌋₊ + 1)).subtype Nat.Prime : PrimeSet) ×ˢ
    (Finset.univ : Finset G))).filter fun z =>
      z.2 ∈ labels G S z.1 ∧ Subgroup.zpowers z.2 = C

theorem mem_below {t : ℝ} (ht : 0 ≤ t) (z : Nat.Primes × G) :
    z ∈ markedBelow S C t ↔
      (z.1.val : ℝ) ≤ t ∧ z.2 ∈ labels G S z.1 ∧ Subgroup.zpowers z.2 = C := by
  constructor
  · intro h
    obtain ⟨hs,hg⟩ := Finset.mem_filter.mp h
    have hq := (Finset.mem_product.mp hs).1
    exact ⟨(Nat.le_floor_iff ht).mp
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_subtype.mp hq))),hg⟩
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_subtype.mpr (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_floor h.1))),Finset.mem_univ _⟩,h.2⟩

theorem below_mono (S : PrimeSet) (C : Subgroup G) : Monotone (markedBelow S C) := by
  intro a b h z hz
  obtain ⟨hp,hl⟩ := Finset.mem_filter.mp hz
  obtain ⟨hr,hg⟩ := Finset.mem_product.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_subtype.mpr (Finset.mem_range.mpr
      ((Finset.mem_range.mp (Finset.mem_subtype.mp hr)).trans_le
        (Nat.succ_le_succ (Nat.floor_mono h)))),hg⟩,hl⟩

theorem ordered : A.left ≤ A.right := by
  have h := (A.pair_spec ⟨_,A.self_fixed⟩).2.1
  exact h.1.le.trans h.2

theorem interval_sdiff :
    markedBelow S C A.right \ markedBelow S C A.left =
      intervalPairs G S X A.first.val (fun _ g => Subgroup.zpowers g = C) := by
  have hl := (Real.exp_pos _).le.trans A.left_lower
  ext z
  rw [Finset.mem_sdiff,mem_below (hl.trans A.ordered),mem_below hl,mem_intervalPairs]
  change (_ ∧ ¬ _) ↔ ((A.left < (z.1.val : ℝ) ∧ (z.1.val : ℝ) ≤ A.right) ∧ _)
  constructor
  · rintro ⟨⟨hr,hz⟩,hne⟩
    exact ⟨⟨lt_of_not_ge (fun e => hne ⟨e,hz⟩),hr⟩,hz⟩
  · rintro ⟨⟨h,hr⟩,hz⟩
    exact ⟨⟨hr,hz⟩,fun e => h.not_ge e.1⟩

theorem difference {V : Type*} [AddCommGroup V] (f : Nat.Primes × G → V) :
    (∑ z ∈ markedBelow S C A.right, f z) - (∑ z ∈ markedBelow S C A.left, f z) =
      ∑ z : A.Eligible, f z.val := by
  rw [← Finset.sum_sdiff_eq_sub (below_mono S C A.ordered), A.interval_sdiff]
  exact (Finset.sum_coe_sort _ f).symm

theorem count_difference :
    ((markedBelow S C A.right).card : ℝ) - (markedBelow S C A.left).card =
      Nat.card A.Eligible := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card] using A.difference (fun _ => (1 : ℝ))

theorem width_difference (f : Nat.Primes × G → ℂ) :
    (∑ z ∈ markedBelow S C A.right, if w z.1 = 0 then f z else 0) -
    (∑ z ∈ markedBelow S C A.left, if w z.1 = 0 then f z else 0) =
      ∑' z : Subtype A.WidthZero, f z.val.val := by
  rw [A.difference (fun z => if w z.1 = 0 then f z else 0),tsum_fintype]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (p := A.WidthZero)
    (fun z => by simp only [Finset.mem_filter,Finset.mem_univ,true_and]; rfl)
    (fun z => f z.val)

end ECPoints.PowerLocal.Box.Silent

#print axioms ECPoints.PowerLocal.Box.Silent.count_difference
#print axioms ECPoints.PowerLocal.Box.Silent.width_difference
