import MRChecks.FieldTest

/-!
# The signed test on a translated fiber

The score may use every reading except the one being centered.
-/
noncomputable section
set_option autoImplicit false
namespace MRField.Phase
open MRChecks Finset
open scoped BigOperators Classical
variable {p : ℕ} [Fact p.Prime]

def centered (j a : ZMod p) : ℝ :=
  (if a = j then 1 else 0) - 1 / (p:ℝ)

theorem bounded (j a : ZMod p) : |centered j a| ≤ 1 := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h := one_div_le_one_div_of_le zero_lt_one hp
  rw [div_one] at h
  have hn : 0 ≤ 1 / (p:ℝ) := by positivity
  unfold centered
  split <;> rw [abs_le] <;> constructor <;> linarith

def test (L : MRChecks.Sampling.Law p) (j : ZMod p) (s : L.Ω) :=
  centered j (L.label s) * L.score s

theorem unit (L : MRChecks.Sampling.Law p) (j : ZMod p) (s : L.Ω) :
    |test L j s| ≤ 1 := by
  rw [test,abs_mul]
  exact (mul_le_mul_of_nonneg_right (bounded _ _) (abs_nonneg _)).trans
    (by rw [one_mul]; exact L.bounded _)

theorem zero (L : MRChecks.Sampling.Law p) (j : ZMod p) :
    (𝔼 s, test L j s) = 0 := by
  have he (a : ZMod p) : (𝔼 s, test L j s) = 𝔼 s, test L a s := by
    obtain ⟨e,he⟩ := L.shift (a-j)
    refine Fintype.expect_equiv e _ _ fun s => ?_
    have hx : L.label s + (a-j) = a ↔ L.label s = j := by
      rw [← eq_sub_iff_add_eq,sub_sub_cancel]
    simp only [test,centered,(he s).1,(he s).2.1,hx]
  have hz (s : L.Ω) : (𝔼 a, test L a s) = 0 := by
    unfold test centered
    rw [← expect_mul,expect_sub_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card,
      ZMod.card]
    simp
  calc
    _ = 𝔼 _ : ZMod p, 𝔼 s, test L j s := (Fintype.expect_const _).symm
    _ = 𝔼 a, 𝔼 s, test L a s := expect_congr rfl (fun a _ => he a)
    _ = 0 := by rw [expect_comm]; simp [hz]

end MRField.Phase
#print axioms MRField.Phase.zero
