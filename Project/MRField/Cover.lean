import MRField.Marking

/-!
# The exact-order characters containing a fixed nontrivial subfield

If the family in question is nonempty, choose one character θ in it
once and for all. Every character χ in the family is a power of θ times
a character of lower order. The cost of the division is bounded by the
fixed integer θ.cost.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

open IntermediateField
variable {k : Type} [Field k] [NumberField k] {p m : ℕ} (hp : p.Prime)
  {B : Ext k} (hb : B ≠ ⊥)

include hp hb

theorem power_kills {χ : Character k} (hn : orderOf χ = p ^ (m+1))
    (h : B ≤ χ.cut) : B.fixingSubgroup ≤ (χ ^ (p ^ m)).ker := by
  have hi := (χ.contains B).mp h
  have he := Subgroup.relIndex_mul_index hi
  rw [← χ.orderOf_eq χ.finiteIndex_ker,hn] at he
  have hd : χ.ker.relIndex B.fixingSubgroup ∣ p ^ m := by
    obtain ⟨i,hil,hei⟩ := (Nat.dvd_prime_pow hp).mp (dvd_of_mul_right_eq _ he)
    have hne : B.fixingSubgroup.index ≠ 1 := by
      rw [← finrank_eq_fixingSubgroup_index (AlgebraicClosure k)]
      exact mt finrank_eq_one_iff.mp hb
    have hlt : i ≠ m+1 := by
      intro t
      rw [hei,t] at he
      exact hne (mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) (he.trans (mul_one _).symm))
    rw [hei]
    exact pow_dvd_pow _ (by omega)
  intro g hg
  rw [Char.mem_ker,Char.pow_apply,← map_pow]
  obtain ⟨r,hr⟩ := hd
  rw [hr,pow_mul]
  exact χ.ker.pow_mem (χ.ker.pow_relIndex_mem hg) r

theorem factor {χ θ : Character k} (hχ : orderOf χ = p ^ (m+1))
    (hθ : orderOf θ = p ^ (m+1)) (hs : B ≤ χ.cut) (ht : B ≤ θ.cut) :
    ∃ i : ℕ, (χ / θ ^ i) ^ (p ^ m) = 1 := by
  have h := ((θ.contains B).mp ht).trans (power_kills hp hb hχ hs)
  obtain ⟨j,hj⟩ := (Char.ker_le_iff_pow ..).mp h
  have hd : orderOf θ ∣ j * p := by
    rw [orderOf_dvd_iff_pow_eq_one,pow_mul,hj,← pow_mul,← pow_succ,← hχ]
    exact pow_orderOf_eq_one _
  rw [hθ,pow_succ] at hd
  obtain ⟨i,hi⟩ := Nat.dvd_of_mul_dvd_mul_right hp.pos hd
  refine ⟨i,?_⟩
  rw [div_pow, ← pow_mul, Nat.mul_comm i, ← hi,hj,div_self']

theorem cover_count (m : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ,
      {χ ∈ marks k (p ^ (m+1)) X | B ≤ χ.cut}.ncard ≤
      p ^ (m+1) * (allMarks k (p ^ m) (X*C)).ncard := by
  by_cases hn : ∃ θ : Character k, orderOf θ = p ^ (m+1) ∧ B ≤ θ.cut
  · obtain ⟨θ,hθ,ht⟩ := hn
    refine ⟨θ.cost,θ.cost_pos,fun X => ?_⟩
    let s : Set (Character k × Character k) :=
      (θ.powers : Set (Character k)) ×ˢ allMarks k (p ^ m) (X*θ.cost)
    let f := fun z : Character k × Character k => z.2 * z.1
    have hf : s.Finite :=
      (Finset.finite_toSet _).prod (all_finite _ _ (pow_ne_zero _ hp.ne_zero))
    have sub : {χ ∈ marks k (p ^ (m+1)) X | B ≤ χ.cut} ⊆ f '' s := by
      rintro χ ⟨⟨hχ,hcost⟩,hs⟩
      obtain ⟨i,hi⟩ := factor hp hb hχ hθ hs ht
      exact ⟨(θ ^ i,χ / θ ^ i),
        ⟨Char.mem_powers.mpr ((Char.ker_le_iff_pow ..).mpr ⟨i,rfl⟩),
        hi, (χ.cost_div _).trans (Nat.mul_le_mul hcost (θ.cost_pow i))⟩,div_mul_cancel _ _⟩
    refine (Set.ncard_le_ncard sub (hf.image f)).trans ((Set.ncard_image_le hf).trans ?_)
    unfold s
    rw [Set.ncard_prod,Set.ncard_coe_finset,Char.card_powers,hθ]
  · refine ⟨1,one_pos,fun X => ?_⟩
    have hem : {χ ∈ marks k (p ^ (m+1)) X | B ≤ χ.cut} = ∅ :=
      Set.eq_empty_of_forall_notMem fun χ h => hn ⟨χ,h.1.1,h.2⟩
    rw [hem,Set.ncard_empty]
    exact Nat.zero_le _

end MRField
#print axioms MRField.cover_count
