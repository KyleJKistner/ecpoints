import MRField.Box
import MRField.KummerCriterion

/-!
# A fixed layer and independent finite inputs

The Kummer condition in this file is for the integral trace-zero module.
All choices, including those failing the order and conductor tests,
are counted in the denominator.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : Type} [Field L] [NumberField L]
  {S : Finset (FinPlace (Arch.number k))} {n : ℕ} [NeZero n]
  {p m : ℕ} [hp : Fact p.Prime]

open Cells Euler
variable {A : Type} {a b X U ε : ℝ} {i J x : ℕ}
  {c : Atom (Arch.number k) n → A} {P : A → Prop}
  {f : Arch.number k →+* L}

variable {ν : Hecke (Arch.number k)} {T : Finset (Key (Arch.number k) n A)}
  {B : ℕ} {H : ℝ}

open SAV

def PositiveBox (c : Atom (Arch.number k) n → A) (P : A → Prop)
    (s : Section S n) (E : Character k → Prop)
    (x B : ℕ) (H a b : ℝ) (J : ℕ) (ε : ℝ) : Prop :=
  let i := steps H B x
  let U := threshold H i J
  ∃ ν ∈ allowed S n, ∃ T, ∃ hr : Ready P U x a b i J T,
    (∀ t : T, Nonempty (Word.option (tag c U i) (good S) t.val) ∧
      Finite (Word.option (tag c U i) (good S) t.val)) ∧
    ε * Nat.card (Box c S U i T) <
      (Nat.card {z : Box c S U i T // target s E x (realize c S U i ν hr.uniq z).val} : ℝ)

theorem positive_box (hH : 2 ≤ H) (he : 0 < ε) (s : Section S n)
    (E : Character k → Prop) (hd : Dense c P s E x B H a b J ε) :
    PositiveBox c P s E x B H a b J ε := by
  let i := steps H B x
  let U := threshold H i J
  obtain ⟨ν,hν,T,hr,h⟩ := hd
  have hc : (Nat.card (Box c S U i T)) = (chamber c S U i ν T).ncard :=
    (Nat.card_congr (realize c S U i ν hr.uniq)).trans (Nat.card_coe_set_eq _)
  have ht := realize_test (ν := ν) (c := c) (S := S) (U := U) (i := i) hr.uniq (target s E x)
  have hf := compact_box (c := c) (threshold_pos hH i J) hν hr
  have hn : 0 < {z ∈ chamber c S U i ν T | target s E x z}.ncard :=
    Nat.cast_pos.mp (lt_of_le_of_lt (mul_nonneg he.le (Nat.cast_nonneg _)) h)
  obtain ⟨w,hw⟩ := Set.nonempty_of_ncard_ne_zero hn.ne'
  have z := (realize c S U i ν hr.uniq).symm ⟨w,hw.1⟩
  refine ⟨ν,hν,T,hr,available hf z,?_⟩
  rw [ht,hc]
  exact h

theorem kummer_boxes (V : AbVar k) (f : Arch.number k →+* L)
    {ζ : L} (hz : IsPrimitiveRoot ζ (p^(m+1)))
    (hs : Regular (p^(m+1)) S) (h : ¬ QuestionA V p (m+1)) :
    ∃ l < m+1, ∃ (B : ℕ) (H a b : ℝ), 0 < B ∧ 2 ≤ H ∧ 0 < a ∧ 0 < b ∧
      ∀ (J : ℕ), 0 < J → 2*a ≤ b*J → ∀ (s : Section S (p^(m+1)))
        (A : Type) (c : Atom (Arch.number k) (p^(m+1)) → A) (P : A → Prop),
        readout c P f → ∃ ε : ℝ, 0 < ε ∧
          ∃ᶠ x : ℕ in atTop, PositiveBox c P s (atLayer V p l (m+1)) x B H a b J ε := by
  rw [kummer_criterion V p (Nat.succ_pos m)] at h
  push Not at h
  obtain ⟨l,hl,ht⟩ := h
  obtain ⟨B,H,a,b,hB,hH,ha,hb,hc⟩ := comparable f hz hs
  refine ⟨l,hl,B,H,a,b,hB,hH,ha,hb, fun J hj hr s A c P hp' => ?_⟩
  obtain ⟨ε,he,hd⟩ := positive_product hB hH ha hb hp' s (atLayer V p l (m+1))
    hj hr (mt (hc J hj s _).mpr ht)
  exact ⟨ε,he,hd.mono fun _ hx => positive_box hH he s _ hx⟩

end Sampling
end MRField
#print axioms MRField.Sampling.kummer_boxes
