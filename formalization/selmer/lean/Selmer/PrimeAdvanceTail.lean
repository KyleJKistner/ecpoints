import Selmer.PrimeAdvanceLaw

/-!
# A simultaneous cutoff without a deterministic support length bound

A first moment controls the length of both completed supports. The
exceptional-field argument is charged once on the same mixture. Off
these events all subsets of both supports have the required properties.
This includes any stage of either exposure, regardless of their order.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.PrimeWindow
open Finset Support
open scoped Classical

variable {Ω U : Type} [Fintype Ω] {good : ℕ → Prop} {C A : ℚ} {W N T : ℕ}
  {s : Ω → Finset ℕ} {μ : Ω → ℚ} {pool : Finset ℕ}

theorem long_support (hμ : ∀ x, 0 ≤ μ x) (valid : Admissible good pool)
    (sub : ∀ x, s x ⊆ pool) (bound : Marginal good C W μ (fun x => rad (s x)))
    (hC : 0 ≤ C) (harmonic : ∑ p ∈ pool, 1 / (p : ℚ) ≤ A * T) (hT : 0 < T) :
    mass μ (fun x => T^2 < (s x).card) * T ≤ C * W * A := by
  have h (p : ℕ) (hp : p ∈ pool) :
      mass μ (fun x => p ∈ s x) ≤ C * W * (1 / (p : ℚ)) := by
    have h₀ := (valid p hp).1
    have he := bound {p} (valid.subset (singleton_subset_iff.mpr hp))
    simp only [rad,prod_singleton,card_singleton,pow_one] at he
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h₀.ne_zero))]
    refine le_trans (mul_le_mul_of_nonneg_right (mass_mono hμ ?_) (Nat.cast_nonneg _)) he
    exact fun x hx => dvd_prod_of_mem (fun q => q) hx
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hT : 0 < (T : ℚ))
  calc
    _ ≤ ∑ p ∈ pool, mass μ (fun x => p ∈ s x) := by
      unfold mass
      rw [sum_comm, sum_mul, sum_mul]
      apply sum_le_sum
      intro x _
      have he : (∑ p ∈ pool, if p ∈ s x then μ x else 0) = ((s x).card : ℚ) * μ x := by
        rw [← sum_filter,show pool.filter (· ∈ s x) = s x by
          ext p
          exact mem_filter.trans (and_iff_right_of_imp (fun hp => sub x hp)),sum_const,nsmul_eq_mul]
      refine le_trans ?_ (le_of_eq ((Eq.trans ?_ he).symm))
      case refine_2 =>
        apply sum_congr rfl
        intro p _
        dsimp only
        split_ifs <;> rfl
      split
      · rename_i hx
        rw [mul_assoc,← sq, mul_comm (μ x)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx.le) (hμ x)
      · rw [zero_mul,zero_mul]
        exact mul_nonneg (Nat.cast_nonneg _) (hμ x)
    _ ≤ ∑ p ∈ pool, C * W * (1 / (p : ℚ)) := sum_le_sum h
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc (C * W)]
      exact mul_le_mul_of_nonneg_left harmonic (mul_nonneg hC (Nat.cast_nonneg _))

private theorem union_mass (hμ : ∀ x, 0 ≤ μ x) (E F : Ω → Prop) :
    mass μ (fun x => E x ∨ F x) ≤ mass μ E + mass μ F := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  specialize hμ x
  by_cases he : E x <;> by_cases hf : F x <;> simp [he,hf,hμ]

/-- All outside choices and all partial supports in a single assertion.
The event is used only for charging loss, never for resampling. -/
def AllSafe (F : BadFields U good) (Y₀ N T : ℕ) (a b : Finset ℕ) : Prop :=
  ∀ O ⊆ a, ∀ P ⊆ a ∪ b, Safe F Y₀ N T O P

private theorem cutoff (q : ℚ) : ∃ n : ℕ, q < (n : ℚ) := by
  refine ⟨q.num.natAbs+1,?_⟩
  have h : (q.num : ℚ) ≤ q.num.natAbs := by
    rw [← Int.cast_natCast]
    exact Int.cast_le.mpr Int.le_natAbs
  conv_lhs => rw [← q.num_div_den]
  rw [div_lt_iff₀ (Nat.cast_pos.mpr q.den_pos)]
  apply lt_of_lt_of_le _ (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Nat.one_le_cast.mpr q.den_pos))
  exact h.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _))

theorem all_safe (F : BadFields U good) (hC : 0 ≤ C) (hW : 0 < W) (A : ℚ)
    {ε : ℚ} (hε : 0 < ε) :
    ∃ T₀ Ymin : ℕ, ∀ T ≥ T₀, ∀ Y₀ ≥ Ymin, ∀ {N : ℕ} {pool : Finset ℕ},
    Admissible good pool → (∑ p ∈ pool, 1 / (p : ℚ)) ≤ A * T →
    ∀ {Ω : Type} [Fintype Ω] (L : Copies Ω good C W) (a b : Ω → Finset ℕ),
    (∀ x, a x ∈ Conductors.supports pool N) → (∀ x, b x ∈ Conductors.supports pool N) →
    (∀ x, L.left x = rad (a x)) → (∀ x, L.right x = rad (b x)) →
    mass L.weight (fun x => ¬AllSafe F Y₀ N T (a x) (b x)) < ε := by
  have hδ : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨Tmin,hTmin⟩ := cutoff (C * W * A / (ε/3))
  obtain ⟨Ymin,hYmin⟩ := BadFields.exceptional_vanishes.{0,0,0} F hC hW hδ
  refine ⟨Tmin+1,Ymin,?_⟩
  intro T hT Y₀ hY N P valid harmonic Ω _ L a b ha hb left right
  have hpos : 0 < T := by omega
  have htail (s : Ω → Finset ℕ) (hs : ∀ x, s x ∈ Conductors.supports P N)
      (hw : Marginal good C W L.weight (fun x => rad (s x))) :
      mass L.weight (fun x => T^2 < (s x).card) < ε/3 := by
    have h := long_support L.nonneg valid (fun x => (Conductors.mem_supports.mp (hs x)).1)
      hw hC harmonic hpos
    have h' := (div_lt_iff₀ hδ).mp (hTmin.trans_le (Nat.cast_le.mpr (show Tmin ≤ T by omega)))
    rw [mul_comm (T : ℚ)] at h'
    exact lt_of_mul_lt_mul_right (h.trans_lt h') (Nat.cast_nonneg _)
  let E := fun x => T^2 < (a x).card
  let G := fun x => T^2 < (b x).card
  have he : mass L.weight E < ε/3 := htail a ha (by
    simpa only [funext left] using L.left_bound)
  have hg : mass L.weight G < ε/3 := htail b hb (by
    simpa only [funext right] using L.right_bound)
  let R := fun (_ : Unit) x => L.left x * L.right x
  have hr := hYmin Y₀ hY L R (fun _ _ => dvd_rfl)
  let B := F.exceptional R Y₀
  have cover (x : Ω) (hx : ¬ AllSafe F Y₀ N T (a x) (b x)) : (E x ∨ G x) ∨ B x := by
    apply Classical.byContradiction
    intro h
    have ha' : (a x).card ≤ T^2 := le_of_not_gt (fun he => h (Or.inl (Or.inl he)))
    have hb' : (b x).card ≤ T^2 := le_of_not_gt (fun hg => h (Or.inl (Or.inr hg)))
    apply hx
    intro O ho S hs
    obtain ⟨asub,ale⟩ := Conductors.mem_supports.mp (ha x)
    obtain ⟨bsub,ble⟩ := Conductors.mem_supports.mp (hb x)
    have both : rad (a x ∪ b x) ∣ rad (a x) * rad (b x) :=
      ⟨rad (a x ∩ b x), Finset.prod_union_inter.symm⟩
    have hd : rad S ∣ rad (a x) * rad (b x) :=
      dvd_trans (prod_dvd_prod_of_subset _ _ (fun p => p) hs) both
    refine ⟨(card_le_card ho).trans ha',?_,(valid.subset (hs.trans (union_subset asub bsub))).pos.ne',
      ?_,?_⟩
    · rw [two_mul]
      exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add ha' hb'))
    · rw [sq]
      exact (Nat.le_of_dvd (Nat.mul_pos (valid.subset asub).pos (valid.subset bsub).pos)
        hd).trans (Nat.mul_le_mul ale ble)
    · intro v hv hvd
      exact lt_of_not_ge (fun huv => h (Or.inr ⟨(),v,hv,huv,by
        dsimp only [R]; rw [left,right]; exact dvd_trans hvd hd⟩))
  apply (mass_mono L.nonneg cover).trans_lt
  have hbg := union_mass L.nonneg E G
  have ha' := union_mass L.nonneg (fun x => E x ∨ G x) B
  change mass L.weight B < ε / 3 at hr
  linarith only [ha',hbg,he,hg,hr]

end Selmer.PrimeWindow
#print axioms Selmer.PrimeWindow.long_support
#print axioms Selmer.PrimeWindow.all_safe
