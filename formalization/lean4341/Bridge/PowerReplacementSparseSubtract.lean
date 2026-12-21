import Bridge.PowerReplacementSparseIdentity

/-!
# Exact accounting of ramification when subtracting splitting events

Subtracting the two identity counts overcounts the desired event at primes
ramified upstairs only. Each such prime costs at most one. Relative ramification
is assumed confined to S, with no bound on ramification in the lower field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 130000
namespace ECPoints.Exclusion.Sparse
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North
open Selmer.Support
open scoped Classical Topology
open ECPoints.Curve.Record ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open IntermediateField

variable (R M : IntermediateField ℚ QB)
    [NumberField R] [NumberField M] [IsGalois ℚ R] [IsGalois ℚ M]
    (le : R ≤ M) (P : Gal(M/ℚ) → Prop)
    (hP : ∀ g : GQ, P (AlgEquiv.restrictNormalHom M g) ↔
      g ∈ R.fixingSubgroup ∧ g ∉ M.fixingSubgroup)
    (S : Finset Nat.Primes) (hr : ∀ q ∉ S, Unram R q → Unram M q)
    {t : ℝ}

omit [NumberField R] [NumberField M] in
include le in
theorem lower_identity (q : Nat.Primes) (h : atPrime M q = 1) : atPrime R q = 1 := by
  have e (L : IntermediateField ℚ QB) [IsGalois ℚ L] :
      atPrime L q = 1 ↔ loc q (frob q) ∈ L.fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker,MonoidHom.mem_ker]
    rfl
  exact (e R).mpr (fixingSubgroup_antitone le ((e M).mp h))

include le hP hr in
theorem difference_count (t : ℝ) :
    let s := (frobeniusBelow M P t).card + (frobeniusBelow M (fun z => z = 1) t).card
    s ≤ (frobeniusBelow R (fun z => z = 1) t).card ∧
      (frobeniusBelow R (fun z => z = 1) t).card ≤ s + S.card := by
  let A := frobeniusBelow M P t
  let B := frobeniusBelow M (fun z => z = 1) t
  let C := frobeniusBelow R (fun z => z = 1) t
  have ha (q : Nat.Primes) : q ∈ A ↔ q ∈ rationalBelow t ∧ Unram M q ∧
      atPrime R q = 1 ∧ atPrime M q ≠ 1 := by
    unfold A
    rw [frobeniusBelow,Finset.mem_filter,event_at R M P hP]
  have hb (q : Nat.Primes) : q ∈ B ↔ q ∈ rationalBelow t ∧ Unram M q ∧ atPrime M q = 1 :=
    Finset.mem_filter
  have hc (q : Nat.Primes) : q ∈ C ↔ q ∈ rationalBelow t ∧ Unram R q ∧ atPrime R q = 1 :=
    Finset.mem_filter
  have lower (q : Nat.Primes) (h : Unram M q) : Unram R q := by
    rw [unram_iff_fix] at h ⊢
    exact fun g hg => fixingSubgroup_antitone le (h g hg)
  have hd : Disjoint A B := Finset.disjoint_left.mpr
    fun q x y => ((ha q).mp x).2.2.2 ((hb q).mp y).2.2
  have hi : A ∪ B ⊆ C := by
    intro q hq
    apply (hc q).mpr
    rcases Finset.mem_union.mp hq with x | y
    · obtain ⟨r,u,e,_⟩ := (ha q).mp x
      exact ⟨r,lower q u,e⟩
    · obtain ⟨r,u,e⟩ := (hb q).mp y
      exact ⟨r,lower q u,lower_identity R M le q e⟩
  have hj : C ⊆ A ∪ B ∪ S := by
    intro q hq
    by_cases hs : q ∈ S
    · exact Finset.mem_union_right _ hs
    obtain ⟨r,u,e⟩ := (hc q).mp hq
    apply Finset.mem_union_left
    by_cases y : atPrime M q = 1
    · exact Finset.mem_union_right _ ((hb q).mpr ⟨r,hr q hs u,y⟩)
    · exact Finset.mem_union_left _ ((ha q).mpr ⟨r,hr q hs u,e,y⟩)
  change A.card + B.card ≤ C.card ∧ C.card ≤ A.card + B.card + S.card
  rw [← Finset.card_union_of_disjoint hd]
  exact ⟨Finset.card_le_card hi,(Finset.card_le_card hj).trans (Finset.card_union_le _ _)⟩

include le hP hr in
theorem difference_error {r m : ℝ}
    (hR : PrimeError R (fun z => z = 1) t r)
    (hM : PrimeError M (fun z => z = 1) t m) : PrimeError M P t (r + m + S.card) := by
  have count := difference_count R M le P hP S hr t
  have h₁ := Nat.cast_le (α := ℝ) |>.2 count.1
  have h₂ := Nat.cast_le (α := ℝ) |>.2 count.2
  push_cast at h₁ h₂
  have e := congrArg (fun x : ℝ => primeMass t * x) (event_portion R M le P hP)
  rw [mul_add] at e
  unfold PrimeError at hR hM ⊢
  rw [abs_le] at hR hM ⊢
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) S.card]

end ECPoints.Exclusion.Sparse

#print axioms ECPoints.Exclusion.Sparse.lower_identity
#print axioms ECPoints.Exclusion.Sparse.difference_count
#print axioms ECPoints.Exclusion.Sparse.difference_error
