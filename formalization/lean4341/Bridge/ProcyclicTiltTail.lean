import Bridge.ProcyclicTiltStep

/-!
# Tail estimate with a cap before any change of law
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open Selmer.Drift
variable {n h : ℕ} {t : List ℚ} {q : ℚ}

def bound (t : List ℚ) (h : ℕ) := decay t * base^h + (1-decay t)*7

theorem tail (tree : Tail n t h q) (ht : Valid t) :
    q * base^n ≤ bound t h := by
  induction tree with
  | finish h =>
    simp only [bound,decay,one_mul,sub_self,zero_mul,add_zero]
    split
    · rename_i hn
      rw [one_mul]
      exact pow_le_pow_right₀ one_le hn
    · rw [zero_mul]
      exact pow_nonneg positive.le _
  | discard t h =>
    rw [zero_mul]
    obtain ⟨ha,hb⟩ := interval ht
    exact add_nonneg (mul_nonneg ha (pow_nonneg positive.le _))
      (mul_nonneg (sub_nonneg.mpr hb) (by norm_num))
  | @mix t h x y b b0 b1 _ _ ih jh =>
    exact (mix_le b0 b1 (ih ht) (jh ht)).trans_eq (by ring)
  | @step t h f a b x y z lo hi a0 a1 b0 b1 test _ _ _ ih jh kh =>
    have ht' : Valid t := fun c hc => ht c (List.mem_cons_of_mem _ hc)
    apply (mix_le a0 a1 (mix_le b0 b1 (ih ht') (jh ht')) (kh ht')).trans
    have key := mul_le_mul_of_nonneg_left (step h f a b (ht f (by simp)).1
      lo hi a0 b1 test) (interval ht').1
    unfold bound
    rw [decay]
    linarith only [key]


open ECPoints.Drift

/-- The cost input m may depend on the entire visible initial data. -/
def cap (t : List ℚ) (n : ℕ) (m : ℚ) : ℚ :=
  min 1 ((7 + decay (t.map lower)*m) / base^n)

theorem interval_cap (ht : Valid t) {m : ℚ} (hm : 0 ≤ m) (n : ℕ) :
    0 ≤ cap t n m ∧ cap t n m ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (add_nonneg (by norm_num)
    (mul_nonneg (interval (valid_lower ht)).1 hm)) (pow_nonneg positive.le _)),min_le_left _ _⟩

theorem exposure_cap {Ω : Type*} {r : Ω → ℕ} {good : Ω → Prop}
    {S : Finset Ω} (ht : Valid t) (law : Exposure r good (t.map lower) h S)
    {m : ℚ} (hm : base^h ≤ m) (n : ℕ) :
    rate S (high r good n) ≤ cap t n m := by
  refine le_min ?_ ((le_div_iff₀ (pow_pos positive n)).mpr ?_)
  · apply div_le_one_of_le₀ _ (mass_nonneg S)
    exact Nat.cast_le.mpr (card_filter_le _ _)
  · apply (tail (law.tail n) (valid_lower ht)).trans
    have hd := (interval (valid_lower ht)).1
    unfold bound
    linarith only [mul_le_mul_of_nonneg_left hm hd,hd]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.tail
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.interval_cap
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.exposure_cap
