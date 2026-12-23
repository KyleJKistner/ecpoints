import MRField.Rich

/-!
# Key sets with a linear supply of preferred slots
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Primes
open Finset Real Prime.PIT
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {n : ℕ} {S D : Finset (FinPlace K)}

open Euler Ray

namespace Cells
variable {U X : ℝ} {i j : ℕ}
variable {A : Type}

variable [NeZero n] {a b : ℝ} {J : ℕ} {c : Atom K n → A}
  {P : A → Prop} {f : K →+* L} {x : Packet n K}

structure Ready (P : A → Prop) (U X a b : ℝ) (i J : ℕ) (T : Finset (Key K n A)) : Prop where
  uniq : simple T
  cost : Euler.val (value U i) T ≤ 2*X
  length : (T.card:ℝ) ≤ a*i
  fixed : ((T.filter frozen).card : ℝ) ≤ a*((i/J:ℕ):ℝ)
  supply : b/2*i ≤ ((T.filter (fresh P)).card : ℝ)

theorem short (ha : 0 < a) (hb : 0 < b) (hi : ℕ) (hr : 2*a ≤ b*J) :
    a*((hi/J:ℕ):ℝ) ≤ b/2*hi := by
  have hd : (((hi/J:ℕ):ℝ) * J) ≤ hi := by exact_mod_cast Nat.div_mul_le_self hi J
  linarith [mul_le_mul_of_nonneg_left hd hb.le,
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) (hi/J))]

theorem ready (hu : 0 < U) (hu' : 1 ≤ width i * U)
    (hp : readout c P f) (hx : x ∈ words q (Letter n) (domain S X) X)
    (hd : x.1 ⊆ D)
    (ht : (x.1.card:ℝ) ≤ a*i) (hi : (1+width i)^x.1.card ≤ 2)
    (hc : ¬ PairEvent (near (width i)) x.1)
    (hl : b*i ≤ number (preferred n f) x)
    (hs : Euler.count (below q D U) x.1 ≤ a*((i/J:ℕ):ℝ))
    (hr : 2*a ≤ b*J) (ha : 0 < a) (hb : 0 < b) :
    let T := Word.key (tag c U i) x
    Ready P U X a b i J T ∧ x ∈ members c S U i T := by
  obtain ⟨h₁,h₂,h₃⟩ := in_room c hu hu' hx hc hi
  have h₄ := h₃.2.1
  have h₅ := (frozen_count c h₄ hd).le.trans hs
  refine ⟨⟨h₁,h₂,?_,h₅,?_⟩,h₃⟩
  · rwa [Word.key_card _ h₄]
  · have h₆ := fresh_count c h₄ hp
    linarith [short ha hb i hr]

end Cells
end Primes
end MRField
#print axioms MRField.Primes.Cells.ready
