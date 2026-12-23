import MRField.Separation

/-!
# Question A is equivalent to the vanishing frequency of rank increases

Unconditional for all prime powers of positive exponent. In particular
there is no hypothesis on a residual representation or rational
isogeny in the passage from ranks to points.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

open SAV MRChecks
open scoped Topology
variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  {p a : ℕ} (hp : p.Prime) (ha : 0 < a)

include hp ha

theorem denominator (k : Type) [Field k] [NumberField k] :
    Tendsto (fun X => (fields k (p ^ a) X).ncard) atTop atTop := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  apply tendsto_atTop.2
  intro b
  have hd := pow_ne_zero (m+1) hp.ne_zero
  let t := (p^(m+1)).totient
  have ht : 0 < t := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd)
  have hr : (0:ℝ) < ((b+1)*t : ℕ) := by positivity
  filter_upwards [advantage k hp m (C := 1) one_pos hr,eventually_ge_atTop 1] with X hx hX
  rw [mul_one,marks_count k _ hd] at hx
  have h₁ : (1:ℝ) ≤ (allMarks k (p^m) X).ncard := by
    rw [Nat.one_le_cast]
    exact Nat.cast_pos.mp (count_pos k (pow_ne_zero _ hp.ne_zero) hX)
  have h₂ := Nat.cast_le.mp ((le_mul_of_one_le_right hr.le h₁).trans hx)
  exact (Nat.le_succ _).trans (Nat.le_of_mul_le_mul_right h₂ ht)

theorem contains_negligible (B : Ext k) (hb : B ≠ ⊥) :
    Tendsto (fun X => fraction (fields k (p^a) X) (fun L => B ≤ L)) atTop (𝓝 0) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  exact fixed_field hp (separation k hp m) B hb

theorem equal_rank_error :
    Tendsto (fun X => fraction (fields k (p^a) X) (fun L => ¬ Stable A L ∧ ¬ Growth A L))
      atTop (𝓝 0) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  let d := p^(m+1)
  have hd : d ≠ 0 := pow_ne_zero _ hp.ne_zero
  obtain ⟨bad,hbad,h⟩ := exceptions A d
  let U := fun B : Ext k => fun L : Ext k => B ≤ L
  have lim : Tendsto (fun X => ∑ B ∈ bad, fraction (fields k d X) (U B)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum bad (fun B hB =>
      contains_negligible hp ha B (hbad B hB).1)
  apply squeeze_zero (fun _ => fraction.nonneg _ _) _ lim
  intro X
  have hf := fields_finite k X hd
  refine le_trans (fraction.mono hf ?_) (fraction.cover hf bad U)
  rintro L ⟨⟨fd,gal,_,e⟩,_⟩ ⟨hne,hng⟩
  exact ((h L e.le).mp hne).resolve_left hng

theorem rank_criterion :
    QuestionA A p a ↔ Tendsto (rankShare A p a) atTop (𝓝 0) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  exact rank_iff A hp (separation k hp m)

theorem marked_criterion :
    QuestionA A p a ↔ Tendsto (fun X => fraction (marks k (p^a) X)
      (fun χ => Growth A χ.cut)) atTop (𝓝 0) := by
  simp only [marking _ _ (pow_ne_zero a hp.ne_zero)]
  exact rank_criterion A hp ha

omit hp in
theorem from_experiments (ho : 2 < p) [h : Fact p.Prime]
    (D : Stability.Input atTop p (rankShare A p a)) : QuestionA A p a := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  exact via_experiments A h.out (separation k h.out m) ho D

end MRField
#print axioms MRField.denominator
#print axioms MRField.equal_rank_error
#print axioms MRField.rank_criterion
#print axioms MRField.marked_criterion
#print axioms MRField.from_experiments
