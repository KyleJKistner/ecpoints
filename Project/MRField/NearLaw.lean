import MRField.RestorePrimes
import MRField.LawPull

/-!
# Conditional laws stable under a small increase in both counts
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical
namespace Sites
open Finset Frobenius Real
open scoped BigOperators

variable {Ω X G : Type} [Fintype Ω] [Fintype X] [Fintype G]
  {e : Ω → X} {p : X → G} {Y δ c κ : ℝ}

def Near (p : X → G) (δ : ℝ) :=
  ∀ B : Finset G, B.Nonempty → ∀ f : G → ℝ, (∀ g, 0 ≤ f g ∧ f g ≤ 1) →
    let N := (Nat.card {u : X // p u ∈ B} : ℝ)
    0 < N ∧ |aggregate p B f / N - (∑ g ∈ B, f g) / B.card| ≤ δ

theorem Near.pull (h : Near p δ) (he : EqualMass e c) : Near (p ∘ e) δ := by
  intro B hb f hf
  have hh := h B hb f hf
  dsimp only
  rw [he.fibre,he.aggregate,mul_div_mul_left _ _ he.pos.ne']
  exact ⟨mul_pos he.pos hh.1,hh.2⟩

omit [Fintype G] in
theorem Near.of_equal {q : X → G} (h : Near p δ) (hf : ∀ x, p x = q x) :
    Near q δ := (funext hf : p = q) ▸ h

theorem Near.conditional (h : Near p δ) (B : Finset G) (hb : B.Nonempty)
    (f : G → ℝ) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1) :
    |(𝔼 u : {x : X // p x ∈ B}, f (p u.val)) - 𝔼 g ∈ B, f g| ≤ δ := by
  have hh := (h B hb f hf).2
  rw [aggregate_sum,Nat.card_eq_fintype_card] at hh
  rwa [Fintype.expect_eq_sum_div_card,expect_eq_sum_div_card]

theorem recover_mean {A B X Y w η t ε : ℝ}
    (hx : 0 < X) (hη : 0 ≤ η) (he : 0 ≤ ε) (ht : 0 ≤ t ∧ t ≤ 1)
    (hA : 0 ≤ B-A ∧ B-A ≤ w) (hX : 0 ≤ Y-X ∧ Y-X ≤ w) (hw : w ≤ η*X)
    (h : |A/X-t| ≤ ε) : |B/Y-t| ≤ ε + η := by
  have hy : 0 < Y := by linarith
  have ha : |A-t*X| ≤ ε*X := by
    have e : A/X-t = (A-t*X)/X := by field_simp
    rwa [e,abs_div,abs_of_pos hx,div_le_iff₀ hx] at h
  have hdel : |(B-t*Y) - (A-t*X)| ≤ w := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg ht.1 hX.1,mul_le_of_le_one_left hX.1 ht.2]
  have e : B/Y-t = (B-t*Y)/Y := by field_simp
  rw [e,abs_div,abs_of_pos hy,div_le_iff₀ hy]
  have tri : |B-t*Y| ≤ |(B-t*Y)-(A-t*X)| + |A-t*X| := by
    simpa only [sub_add_cancel] using abs_add_le ((B-t*Y)-(A-t*X)) (A-t*X)
  refine tri.trans ((add_le_add hdel ha).trans ?_)
  nlinarith [mul_nonneg (add_nonneg he hη) hX.1]

omit [Fintype G] in
theorem average_range (B : Finset G) (hb : B.Nonempty) (f : G → ℝ)
    (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1) :
    0 ≤ (∑ g ∈ B, f g) / B.card ∧ (∑ g ∈ B, f g) / B.card ≤ 1 := by
  rw [← expect_eq_sum_div_card]
  exact ⟨Finset.le_expect hb (fun g _ => (hf g).1),Finset.expect_le hb (fun g _ => (hf g).2)⟩

end Sites
end MRField
#print axioms MRField.Sites.recover_mean
