import Bridge.PowerLocalSplitChoices

/-!
# Splitting off a finite set of tame primes

T may overlap the original excluded set S. Recording the allowed labels in T
and deleting those factors gives an equivalence at every real cutoff.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
namespace ECPoints.PowerLocal.Split
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {S T : PrimeSet} {X : ℝ}

section Restore
variable (b : BadChoices G S T) (y : Sample G (S ∪ T) (X / cost b))

theorem support_disjoint : Disjoint (chosen b) (support y) := by
  refine Finset.disjoint_left.mpr fun q hq hy => ?_
  exact outside y hy (Finset.mem_union_right _ (chosen_subset b hq))

theorem product_restore :
    modulus (chosen b ∪ support y) = modulus (chosen b) * y.1.val := by
  rw [← modulus_support y]
  exact Finset.prod_union (support_disjoint b y)

private theorem restore_bound : (modulus (chosen b ∪ support y) : ℝ) ≤ X := by
  rw [product_restore, Nat.cast_mul, mul_comm]
  exact (le_div_iff₀ (cost_pos b)).mp (sample_le y)

private theorem restore_label :
    ∀ q ∈ chosen b ∪ support y, (if q ∈ T then badValue b q else value y q) ∈ labels G S q := by
  intro q hq
  rcases Finset.mem_union.mp hq with h | h
  · rw [ite_eq_left (chosen_subset b h)]
    exact bad_label b h
  · have ht : q ∉ T := fun hq => outside y h (Finset.mem_union_right _ hq)
    rw [ite_eq_right ht]
    simpa only [labels, Finset.mem_union, ht, or_false] using value_label y h

def restore : Sample G S X :=
  ofSupport (chosen b ∪ support y) (fun q => if q ∈ T then badValue b q else value y q)
    (restore_label b y) (restore_bound b y)

theorem support_restore : support (restore b y) = chosen b ∪ support y :=
  support_ofSupport _ _ _ _

theorem modulus_restore : (restore b y).1.val = modulus (chosen b) * y.1.val :=
  product_restore b y

theorem value_restore (q : Nat.Primes) :
    value (restore b y) q = if q ∈ T then badValue b q else value y q := by
  rw [restore, value_ofSupport]
  split
  · rfl
  · rename_i hn
    split
    · exact (by_contra fun h => hn (Finset.mem_union_left _
        ((bad_ne_one_iff b q).mp (Ne.symm h))))
    · exact (value_off y (fun h => hn (Finset.mem_union_right _ h))).symm

theorem record_restore : record T (restore b y) = b := by
  funext q
  apply Subtype.ext
  change value (restore b y) q.val = _
  rw [value_restore, ite_eq_left q.property]
  exact dite_eq_left q.property

end Restore

theorem restore_record (T : PrimeSet) (x : Sample G S X) :
    restore (record T x) (keep T x) = x := by
  apply ext
  intro q
  rw [value_restore]
  split
  · exact badValue_record _ _ ‹_›
  · exact value_keep _ _ ‹_›

private theorem heq_of_values {Y : ℝ} (x : Sample G S X) (y : Sample G S Y)
    (he : X = Y) (h : ∀ q, value x q = value y q) : HEq x y := by
  subst Y
  exact heq_of_eq (ext h)

theorem keep_restore (b : BadChoices G S T) (y : Sample G (S ∪ T) (X / cost b)) :
    HEq (keep T (restore b y)) y := by
  apply heq_of_values
  · rw [record_restore]
  · intro q
    by_cases h : q ∈ T
    · have hu : q ∈ S ∪ T := Finset.mem_union_right _ h
      exact (value_off _ (fun ha => outside _ ha hu)).trans
        (value_off y (fun ha => outside y ha hu)).symm
    · rw [value_keep T _ h, value_restore, ite_eq_right h]

/-- A tame sample with exclusions S splits into a finite choice on T and
a residual sample outside S ∪ T with the corresponding scaled cutoff. -/
def equiv (G : Type) [CommGroup G] [Fintype G] (S T : PrimeSet) (X : ℝ) :
    Sample G S X ≃ Σ b : BadChoices G S T, Sample G (S ∪ T) (X / cost b) where
  toFun x := ⟨record T x, keep T x⟩
  invFun a := restore a.1 a.2
  left_inv := restore_record T
  right_inv a := Sigma.ext (record_restore a.1 a.2) (keep_restore a.1 a.2)

theorem equiv_modulus (T : PrimeSet) (x : Sample G S X) :
    x.1.val = modulus (chosen (equiv G S T X x).1) * (equiv G S T X x).2.1.val :=
  modulus_keep T x

theorem equiv_outside (T : PrimeSet) (x : Sample G S X) {q : Nat.Primes} (h : q ∉ T) :
    value (equiv G S T X x).2 q = value x q :=
  value_keep T x h

theorem equiv_inside (T : PrimeSet) (x : Sample G S X) {q : Nat.Primes} (h : q ∈ T) :
    badValue (equiv G S T X x).1 q = value x q :=
  badValue_record T x h

theorem equiv_mem_factors (T : PrimeSet) (x : Sample G S X) (q : Nat.Primes) :
    q.val ∈ (equiv G S T X x).2.1.val.primeFactors ↔
      q.val ∈ x.1.val.primeFactors ∧ q ∉ T := by
  change q.val ∈ (keep T x).1.val.primeFactors ↔ _
  rw [← mem_support, support_keep, Finset.mem_sdiff, mem_support]

/-- Every surviving dependent label is the original element of G. -/
theorem equiv_label (T : PrimeSet) (x : Sample G S X)
    (q : ↥x.1.val.primeFactors) (h : prime q ∉ T) :
    ((equiv G S T X x).2.2
      ⟨q.val, (equiv_mem_factors T x (prime q)).mpr ⟨q.property, h⟩⟩).val = (x.2 q).val := by
  let r : ↥(equiv G S T X x).2.1.val.primeFactors :=
    ⟨q.val, (equiv_mem_factors T x (prime q)).mpr ⟨q.property, h⟩⟩
  exact (value_factor (equiv G S T X x).2 r).symm.trans
    ((equiv_outside T x h).trans (value_factor x q))

theorem sample_card (G : Type) [CommGroup G] [Fintype G] (S T : PrimeSet) (X : ℝ) :
    Nat.card (Sample G S X) =
      ∑ b : BadChoices G S T, Nat.card (Sample G (S ∪ T) (X / cost b)) :=
  (Nat.card_congr (equiv G S T X)).trans Nat.card_sigma

end ECPoints.PowerLocal.Split
