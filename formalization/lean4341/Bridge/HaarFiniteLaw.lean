import Bridge.JointHaarReduction

/-!
# Transfer of finite matrix estimates in a fixed dimension

A finite randomization may give several matrices to the same marked map.
Charge an incorrect presentation by its mass, then sum the signed errors for
individual matrix values tested against arbitrary sets of profiles. All errors
are measured in the original sample, without dividing by a stratum mass.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

namespace ECPoints.Conductor.HaarFinite

open ECPoints.Statement
open scoped Classical

variable {α β T : Type*} [Fintype T]

/-- Conditional distribution on matrices, given the sampled marked map. -/
structure Kernel (α T : Type*) [Fintype T] where
  weight : α → T → ℝ
  nonneg : ∀ x t, 0 ≤ weight x t
  total : ∀ x, ∑ t, weight x t = 1

/-- Joint mass in the retained dimension for which the assigned matrix
does not present the required module. -/
def failure (S : Set α) (keep : α → Prop) (valid : α → T → Prop)
    (K : Kernel α T) : ℝ :=
  uniformExpect S fun x => ∑ t, if keep x ∧ ¬valid x t then K.weight x t else 0

/-- Deviation at one matrix value on a specified set of retained profiles. -/
def atomError (S : Set α) (keep : α → Prop) (profile : α → β) (K : Kernel α T)
    (t : T) (P : β → Prop) : ℝ :=
  uniformExpect S fun x =>
    if keep x ∧ P (profile x) then K.weight x t - (Nat.card T : ℝ)⁻¹ else 0

/-- Input from finite matrix counting. The kernel and bounds are chosen
before the profile test. -/
def MatrixEstimate (S : Set α) (keep : α → Prop) (profile : α → β)
    (valid : α → T → Prop) (ε : ℝ) : Prop :=
  ∃ (K : Kernel α T) (δ : T → ℝ),
    failure S keep valid K + ∑ t, δ t < ε ∧
    ∀ t P, |atomError S keep profile K t P| ≤ δ t

theorem prob_eq_expect {S : Set α} (hS : S.Finite) (P : α → Prop) :
    uniformProb S P = uniformExpect S (fun x => if P x then 1 else 0) := by
  let := hS.fintype
  unfold uniformProb uniformExpect
  rw [tsum_fintype, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  simp only [Set.mem_ofPred_eq]

theorem prob_univ_eq_sum (P : T → Prop) :
    uniformProb Set.univ P = ∑ t, if P t then (Nat.card T : ℝ)⁻¹ else 0 := by
  rw [prob_eq_expect (Set.toFinite _), uniformExpect, tsum_fintype,
    Nat.card_congr (Equiv.Set.univ T), Finset.sum_div]
  apply Fintype.sum_equiv (Equiv.Set.univ T)
  intro t
  change (if P t.1 then (1 : ℝ) else 0) / _ = if P t.1 then _ else _
  split <;> simp

private theorem expect_abs_sub_le {S : Set α} (hS : S.Finite)
    (f g h : α → ℝ) (hfg : ∀ x ∈ S, |f x - g x| ≤ h x) :
    |uniformExpect S f - uniformExpect S g| ≤ uniformExpect S h := by
  let := hS.fintype
  simp only [uniformExpect, tsum_fintype, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.card S))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => hfg x.1 x.2)

private theorem row_error_le (keep act : Prop) (valid test : T → Prop)
    (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (hpres : keep → ∀ t, valid t → (act ↔ test t)) :
    |(if keep ∧ act then 1 else 0) - ∑ t, (if keep ∧ test t then w t else 0)| ≤
      ∑ t, if keep ∧ ¬valid t then w t else 0 := by
  have hact : (if keep ∧ act then 1 else (0 : ℝ)) =
      ∑ t, if keep ∧ act then w t else 0 := by
    rw [Finset.sum_ite_irrel, hw1, Finset.sum_const_zero]
  rw [hact, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  by_cases hk : keep
  · by_cases hv : valid t
    · simp [hk, hv, hpres hk t hv]
    · by_cases ha : act <;> by_cases ht : test t <;>
        simp [hk, hv, ha, ht, abs_of_nonneg (hw t), hw t]
  · simp [hk]

private theorem expect_atom_sum {S : Set α} (hS : S.Finite) (keep : α → Prop)
    (profile : α → β) (K : Kernel α T) (test : β → T → Prop) :
    uniformExpect S (fun x => ∑ t, if keep x ∧ test (profile x) t then K.weight x t else 0) -
      uniformExpect S (fun x => if keep x then uniformProb Set.univ (test (profile x)) else 0) =
    ∑ t, atomError S keep profile K t (fun b => test b t) := by
  let := hS.fintype
  simp only [uniformExpect, atomError, tsum_fintype]
  rw [← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_comm
    (s := Finset.univ (α := T))]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hk : keep x.1
  · simp only [hk, true_and, ↓reduceIte, prob_univ_eq_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split <;> simp
  · simp [hk]

/-- Quantitative transfer for one profile-dependent test. -/
theorem profile_test_le {S : Set α} (hS : S.Finite) (keep : α → Prop)
    (profile : α → β) (valid : α → T → Prop) (K : Kernel α T)
    (act : α → Prop) (test : β → T → Prop)
    (hpres : ∀ x ∈ S, keep x → ∀ t, valid x t → (act x ↔ test (profile x) t)) :
    |uniformProb S (fun x => keep x ∧ act x) -
      uniformExpect S (fun x => if keep x then uniformProb Set.univ (test (profile x)) else 0)| ≤
    failure S keep valid K + ∑ t, |atomError S keep profile K t (fun b => test b t)| := by
  rw [prob_eq_expect hS]
  let tmp := fun x => ∑ t, if keep x ∧ test (profile x) t then K.weight x t else 0
  refine (abs_sub_le _ (uniformExpect S tmp) _).trans (add_le_add ?_ ?_)
  · refine expect_abs_sub_le hS _ _ _ fun x hx => ?_
    convert row_error_le (keep x) (act x) (valid x) (test (profile x))
        (K.weight x) (K.nonneg x) (K.total x) (hpres x hx) using 1
    congr 3
  · unfold tmp
    rw [expect_atom_sum hS keep profile K test]
    exact Finset.abs_sum_le_sum_abs _ _

/-- Uniform transfer for every test compatible with the valid presentations. -/
theorem MatrixEstimate.transfer {S : Set α} (hS : S.Finite) {keep : α → Prop}
    {profile : α → β} {valid : α → T → Prop} {ε : ℝ}
    (h : MatrixEstimate S keep profile valid ε)
    (act : α → Prop) (test : β → T → Prop)
    (hpres : ∀ x ∈ S, keep x → ∀ t, valid x t → (act x ↔ test (profile x) t)) :
    |uniformProb S (fun x => keep x ∧ act x) -
      uniformExpect S (fun x => if keep x then uniformProb Set.univ (test (profile x)) else 0)| <
    ε := by
  obtain ⟨K, δ, hδ, hK⟩ := h
  exact (profile_test_le hS keep profile valid K act test hpres).trans_lt
    ((add_le_add le_rfl (Finset.sum_le_sum fun t _ => hK t _)).trans_lt hδ)

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.profile_test_le
#print axioms ECPoints.Conductor.HaarFinite.MatrixEstimate.transfer
