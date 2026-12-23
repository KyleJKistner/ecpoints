import MRField.Normalization

/-!
# Uniform probability law for a short interval
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Frobenius
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Prime.PIT Local IntermediateField Finset
open scoped Classical
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {p : Nat.Primes} {G : Type} [Group G]

variable {M : IntermediateField ℚ ℂ} [NumberField M] {q : GK K →* G}
open Real NumberField OAI.NumberTheory.RankCircuits.PNT ZetaPrime

open CyclicTests
variable [Fintype G] {R : Finset Nat.Primes} {n : ℕ} [NeZero n] {C t u : ℝ}

theorem normalized [IsTotallyComplex K] (hC : 0 < C) (hu : Uniform C) (hz : Lines)
    (hq : IsLocallyConstant q) (sur : Function.Surjective q)
    (hM : Corresponds q ⊥ M) (a : Avoid M R)
    {Y δ : ℝ} (hy : 0 < Y) (hl : 1 ≤ log Y) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hn : ∀ g : G, g^n = 1) (hs : 4 * envelope G n M R C * exp (-log Y/8) ≤ δ^2)
    (f : G → ℝ) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1) :
    let Z := sample q n (fun _ => 1) R Y δ
    δ * Y * Fintype.card G / 2 ≤ log Y * Z ∧ 0 < Z ∧
    |sample q n f R Y δ / Z - (∑ g, f g) / Fintype.card G| ≤ 8*δ := by
  have hb (f : G → ℝ) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1) :
      |log Y * sample q n f R Y δ - (δ*Y) * ∑ g, f g| ≤
        (2*δ)*(δ*Y*Fintype.card G) := by
    exact (interval_law hC hu hz hq sur hM a hy hl hd (by linarith) hn f hf).trans
      ((mul_le_mul_of_nonneg_right (small_remainder G n M R hd hs)
      (mul_pos hd hy).le).trans_eq (by ring))
  have he := hb (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  have hg : 0 < (Fintype.card G:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu' : ∑ g, f g ≤ (Fintype.card G : ℝ) :=
    (sum_le_card_nsmul _ _ 1 (fun g _ => (hf g).2)).trans_eq (by simp)
  have h := compare_ratios (zero_lt_one.trans_le hl) (mul_pos hd hy) hg
    (sum_nonneg (fun g _ => (hf g).1)) hu' (by positivity) (by linarith) (hb f hf) he
  rw [show 4*(2*δ) = 8*δ by ring] at h
  exact h

end MRField.Frobenius
#print axioms MRField.Frobenius.normalized
