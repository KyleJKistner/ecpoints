import MRField.SplitType

/-! # The exact order of a tame letter occurs among local roots of unity -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical
namespace Auxiliary
open Local Place Finset IntermediateField Frobenius Ray Primes
variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {n m : ℕ} [NeZero n] [NeZero m] {r : Nat.Primes}

theorem local_root {v : FinPlace K} (ht : ¬ v.resPrime.val ∣ m)
    (w : Letter m v) (hw : orderOf w.val.val = n) :
    ∃ z : v.place.Completion, IsPrimitiveRoot z n := by
  let F := v.place.Completion
  have hd : n ∣ Nat.card (rootsOfUnity m F) := by
    rw [← count_choices v (NeZero.ne m) ht,← alphabet_size (NeZero.ne m)]
    rw [← hw]
    exact (orderOf_dvd_of_pow_eq_one (congrArg (fun a : Ray.Alphabet m v => a.val)
      (show w.val ^ Nat.card (Ray.Alphabet m v) = 1 from pow_card_eq_one')))
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := rootsOfUnity m F)
  have hpr : IsPrimitiveRoot (g.val.val : F) (Nat.card (rootsOfUnity m F)) := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    exact orderOf_units.trans ((orderOf_injective (rootsOfUnity m F).subtype
      Subtype.val_injective g).trans hg)
  obtain ⟨b,hb⟩ := hd
  have hbn : b ≠ 0 := fun e => (Nat.card_pos (α := rootsOfUnity m F)).ne'
    (by rw [hb,e,mul_zero])
  have h := hpr.pow_of_dvd hbn (dvd_of_mul_left_eq n hb.symm)
  rw [hb,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hbn)] at h
  exact ⟨_,h⟩

theorem order_bounds {v : FinPlace K} (w : Letter m v) :
    1 < orderOf w.val.val ∧ orderOf w.val.val ∣ m := by
  have hd := orderOf_dvd_of_pow_eq_one ((alphabet_iff (NeZero.ne m) _).mp w.val.prop)
  have h : orderOf w.val.val ≠ 1 :=
    fun he => w.prop (Subtype.ext (orderOf_eq_one_iff.mp he))
  exact ⟨lt_of_le_of_ne (Nat.pos_of_dvd_of_pos hd (NeZero.pos m)) (Ne.symm h),hd⟩

theorem high_order {p a : ℕ} [hp : Fact p.Prime] (odd : 2 < p)
    {v : FinPlace K} (w : Letter (p^(a+1)) v) : 2 < orderOf w.val.val := by
  obtain ⟨ho,hd⟩ := order_bounds w
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp.out).mp hd
  rw [hj] at ho ⊢
  have hn : j ≠ 0 := fun he => (lt_irrefl 1) (by simpa [he] using ho)
  exact odd.trans_le (le_self_pow₀ hp.out.one_lt.le hn)

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.local_root
#print axioms MRField.Auxiliary.high_order
