import Bridge.PowerLocalSplitSupport

/-!
# Recording a fixed set of tame primes

At each prime in T the identity records absence. Primes already in S
therefore contribute just a single choice and carry no cost.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5500
namespace ECPoints.PowerLocal.Split
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame
open scoped Classical

abbrev BadChoices (G : Type) [CommGroup G] [Fintype G] (S T : PrimeSet) :=
  ∀ q : T, ↥(insert (1 : G) (labels G S q.val))

variable {G : Type} [CommGroup G] [Fintype G] {S T : PrimeSet} {X : ℝ}

instance badChoices_nonempty : Nonempty (BadChoices G S T) :=
  ⟨fun _ => ⟨1, Finset.mem_insert_self _ _⟩⟩

def badValue (b : BadChoices G S T) (q : Nat.Primes) : G :=
  if h : q ∈ T then (b ⟨q, h⟩).val else 1

def chosen (b : BadChoices G S T) : PrimeSet := T.filter fun q => badValue b q ≠ 1

def cost (b : BadChoices G S T) : ℝ := modulus (chosen b)

theorem cost_pos (b : BadChoices G S T) : 0 < cost b :=
  Nat.cast_pos.mpr (modulus_pos _)

theorem cost_eq_prod (b : BadChoices G S T) :
    cost b = ∏ q ∈ chosen b, (q.val : ℝ) := by
  rw [cost, modulus, Nat.cast_prod]

theorem chosen_subset (b : BadChoices G S T) : chosen b ⊆ T :=
  Finset.filter_subset _ _

theorem bad_ne_one_iff (b : BadChoices G S T) (q : Nat.Primes) :
    badValue b q ≠ 1 ↔ q ∈ chosen b := by
  rw [chosen, Finset.mem_filter]
  exact ⟨fun h => ⟨by_contra fun hn => h (dite_eq_right hn), h⟩, And.right⟩

theorem bad_label (b : BadChoices G S T) {q : Nat.Primes} (h : q ∈ chosen b) :
    badValue b q ∈ labels G S q := by
  have hq : q ∈ T := chosen_subset b h
  have he : badValue b q ∈ insert (1 : G) (labels G S q) := by
    rw [badValue, dite_eq_left hq]
    exact (b ⟨q, hq⟩).property
  exact (Finset.mem_insert.mp he).resolve_left ((bad_ne_one_iff b q).mpr h)

theorem chosen_outside (b : BadChoices G S T) {q : Nat.Primes} (h : q ∈ chosen b) :
    q ∉ S := by
  intro hs
  have he := bad_label b h
  simp [labels, hs] at he

theorem bad_one_of_mem (b : BadChoices G S T) {q : Nat.Primes} (h : q ∈ S) :
    badValue b q = 1 :=
  by_contra fun hn => chosen_outside b ((bad_ne_one_iff b q).mp hn) h

def record (T : PrimeSet) (x : Sample G S X) : BadChoices G S T :=
  fun q => ⟨value x q.val, Finset.mem_insert.mpr
    (or_iff_not_imp_left.mpr fun h => value_label x ((value_ne_one_iff x q.val).mp h))⟩

theorem badValue_record (T : PrimeSet) (x : Sample G S X) {q : Nat.Primes} (hq : q ∈ T) :
    badValue (record T x) q = value x q := dite_eq_left hq

theorem chosen_record (T : PrimeSet) (x : Sample G S X) :
    chosen (record T x) = support x ∩ T := by
  ext q
  by_cases h : q ∈ T
  · rw [← bad_ne_one_iff, badValue_record T x h, value_ne_one_iff, Finset.mem_inter]
    exact (and_iff_left h).symm
  · exact iff_of_false (fun hq => h (chosen_subset _ hq)) (fun hq => h (Finset.mem_inter.mp hq).2)

theorem product_record (T : PrimeSet) (x : Sample G S X) :
    modulus (chosen (record T x)) * modulus (support x \ T) = x.1.val := by
  rw [chosen_record]
  exact (Finset.prod_inter_mul_prod_sdiff (support x) T (fun q => q.val)).trans (modulus_support x)

private theorem keep_bound (T : PrimeSet) (x : Sample G S X) :
    (modulus (support x \ T) : ℝ) ≤ X / cost (record T x) := by
  rw [le_div_iff₀ (cost_pos _), mul_comm, cost, ← Nat.cast_mul, product_record]
  exact sample_le x

private theorem keep_label (T : PrimeSet) (x : Sample G S X) :
    ∀ q ∈ support x \ T, value x q ∈ labels G (S ∪ T) q := by
  intro q hq
  obtain ⟨h, ht⟩ := Finset.mem_sdiff.mp hq
  have hv := value_label x h
  simpa only [labels, Finset.mem_union, ht, or_false] using hv

def keep (T : PrimeSet) (x : Sample G S X) : Sample G (S ∪ T) (X / cost (record T x)) :=
  ofSupport (support x \ T) (value x) (keep_label T x) (keep_bound T x)

theorem support_keep (T : PrimeSet) (x : Sample G S X) :
    support (keep T x) = support x \ T :=
  support_ofSupport _ _ _ _

theorem value_keep (T : PrimeSet) (x : Sample G S X) {q : Nat.Primes} (h : q ∉ T) :
    value (keep T x) q = value x q := by
  rw [keep, value_ofSupport]
  split
  · rfl
  · rename_i hn
    exact (value_off x (fun hs => hn (Finset.mem_sdiff.mpr ⟨hs, h⟩))).symm

theorem modulus_keep (T : PrimeSet) (x : Sample G S X) :
    x.1.val = modulus (chosen (record T x)) * (keep T x).1.val :=
  (product_record T x).symm

end ECPoints.PowerLocal.Split
