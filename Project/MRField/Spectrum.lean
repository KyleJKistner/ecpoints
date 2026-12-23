import MRField.Increment

/-!
# From ray indices to counts with prescribed tame support
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Ray
open Place Idele
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  {S T : Finset (FinPlace K)} {v : FinPlace K}

def region (S : Finset (FinPlace K)) : Set (Place K) :=
  Set.range Place.inf ∪ Place.fin '' (S : Set (FinPlace K))

theorem finite_region (S : Finset (FinPlace K)) : (region S).Finite :=
  (Set.finite_range _).union (S.finite_toSet.image _)

@[simp] theorem in_region : .fin v ∈ region S ↔ v ∈ S := by simp [region]

omit [NumberField K] in
theorem region_mono (h : S ⊆ T) : region S ⊆ region T :=
  Set.union_subset_union_right _ (Set.image_mono h)

theorem region_insert : region (insert v S) = insert (.fin v) (region S) := by
  ext w
  cases w <;> simp [region]

def Good (S : Finset (FinPlace K)) (n : ℕ) : Prop := Saturated (region S) n

theorem exists_good (K : Type) [Field K] [NumberField K] (hn : n ≠ 0) :
    ∃ S : Finset (FinPlace K), Good S n := by
  obtain ⟨U,hU,_,hs⟩ := exists_saturated K hn
  have hi : Function.Injective (Place.fin (K := K)) := fun _ _ e => Place.fin.inj e
  refine ⟨(hU.preimage hi.injOn).toFinset,hs.mono ?_⟩
  rintro (v|v) hv
  · exact Or.inl ⟨v,rfl⟩
  · exact in_region.mpr ((hU.preimage hi.injOn).mem_toFinset.mpr hv)

theorem Good.mono (hg : Good S n) (h : S ⊆ T) : Good T n :=
  Saturated.mono hg (region_mono h)

def allowed (S : Finset (FinPlace K)) (n : ℕ) : Set (Hecke K) :=
  {ψ | ψ ^ n = 1 ∧ Cond.ram ψ ⊆ S}

theorem allowed_eq (S : Finset (FinPlace K)) (n : ℕ) :
    allowed S n = ↑(Hecke.ann (ray (region S) n)) := by
  ext ψ
  change _ ∧ _ ↔ ψ ∈ Hecke.ann _
  rw [membership,ψ.tail_le_ker_iff _ (fun v => .inl ⟨v,rfl⟩),and_comm]
  simp only [Finset.subset_iff,Cond.mem_ram,in_region]
  exact and_congr_left' (forall_congr' fun _ => by tauto)

theorem allowed_finite (S : Finset (FinPlace K)) (hn : n ≠ 0) : (allowed S n).Finite := by
  rw [allowed_eq]
  exact finite hn (finite_region S)

theorem allowed_pos (S : Finset (FinPlace K)) (hn : n ≠ 0) : 0 < (allowed S n).ncard := by
  apply (Set.ncard_pos (allowed_finite S hn)).mpr
  exact ⟨1,one_pow n,by simp [Cond.ram]⟩

theorem allowed_size (S : Finset (FinPlace K)) (hn : n ≠ 0) :
    (allowed S n).ncard = (ray (region S) n).index := by
  rw [allowed_eq,← Nat.card_coe_set_eq]
  have op := open_ray hn (finite_region S)
  have hd : diag.range ≤ ray (region S) n := le_sup_right
  have := Idele.finiteIndex op hd
  exact Hecke.card_ann op hd

theorem allowed_step (hg : Good S n) (hn : n ≠ 0) (hv : v ∉ S) :
    (allowed (insert v S) n).ncard = choices n (.fin v) * (allowed S n).ncard := by
  rw [allowed_size _ hn,allowed_size _ hn,region_insert]
  exact increment (finite_region S) hg (mt in_region.mp hv)

def base (S : Finset (FinPlace K)) (n : ℕ) (T : Finset (FinPlace K)) : Set (Hecke K) :=
  {ψ | ψ ^ n = 1 ∧ Cond.ram ψ \ S = T}

theorem base_finite (S T : Finset (FinPlace K)) (hn : n ≠ 0) : (base S n T).Finite := by
  apply (allowed_finite (S ∪ T) hn).subset
  rintro ψ ⟨h,hT⟩
  refine ⟨h,fun v hv => Finset.mem_union.mpr (or_iff_not_imp_left.mpr fun hn' => ?_)⟩
  rw [← hT]
  exact Finset.mem_sdiff.mpr ⟨hv,hn'⟩

def weight (n : ℕ) (v : FinPlace K) := choices n (.fin v) - 1

theorem split (hn : n ≠ 0) (hv : v ∉ S) (ht : v ∉ T) :
    (base (insert v S) n T).ncard =
      (base S n T).ncard + (base S n (insert v T)).ncard := by
  have hd : Disjoint (base S n T) (base S n (insert v T)) := by
    rintro _ h₁ h₂ ψ hψ
    exact ht ((show T = insert v T from (h₁ hψ).2.symm.trans (h₂ hψ).2).symm ▸
      Finset.mem_insert_self v T)
  rw [← Set.ncard_union_eq hd (base_finite _ _ hn) (base_finite _ _ hn)]
  congr 1
  ext ψ
  simp only [base,Set.mem_union,Set.mem_ofPred_eq,← and_or_left]
  refine and_congr_right fun _ => ?_
  rw [Finset.ext_iff,Finset.ext_iff,Finset.ext_iff]
  simp only [Finset.mem_sdiff,Finset.mem_insert]
  constructor
  · intro h
    by_cases hr : v ∈ Cond.ram ψ
    · right
      intro w
      by_cases e : w = v
      · subst w; simp [hv,hr]
      · simpa [e] using h w
    · left
      intro w
      by_cases e : w = v
      · subst w; simp [hr,ht]
      · simpa [e] using h w
  · rintro (h|h) w <;> by_cases e : w = v
    all_goals first | subst w; simp [ht] | simpa [e] using h w

theorem exact_count (hg : Good S n) (hn : n ≠ 0) (h : Disjoint T S) :
    (base S n T).ncard = (allowed S n).ncard * ∏ v ∈ T, weight n v := by
  induction T using Finset.induction_on generalizing S with
  | empty =>
    rw [Finset.prod_empty, mul_one]
    simp [base,allowed,Finset.sdiff_eq_empty_iff_subset]
  | @insert v T ht ih =>
    obtain ⟨hv,hT⟩ := Finset.disjoint_insert_left.mp h
    have hi := split hn hv ht
    rw [ih (hg.mono (Finset.subset_insert v S)) (Finset.disjoint_insert_right.mpr ⟨ht,hT⟩),
      ih hg hT,allowed_step hg hn hv] at hi
    rw [Finset.prod_insert ht,weight,← mul_assoc,mul_comm _ (choices _ _ - 1),
      Nat.sub_mul,one_mul,Nat.sub_mul,hi,Nat.add_sub_cancel_left]

end Ray
end MRField
#print axioms MRField.Ray.exact_count
