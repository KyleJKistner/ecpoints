import MRField.ReadyTrials

/-!
# Question A on a single product of prime choices

A failure of Question A forces a fixed positive proportion of actual
marked rank jumps in a sequence of products. One may sort the large
primes even by a finer statistic than the preferred label test.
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

open SAV

def jumps (B : AbVar k) (χ : Character k) := Growth B χ.cut

theorem obstruction (V : AbVar k) (f : Arch.number k →+* L)
    {ζ : L} (hz : IsPrimitiveRoot ζ (p^(m+1)))
    (hs : Regular (p^(m+1)) S)
    (h : ¬ QuestionA V p (m+1)) :
    ∃ (B : ℕ) (H a b : ℝ), 0 < B ∧ 2 ≤ H ∧ 0 < a ∧ 0 < b ∧
      ∀ (J : ℕ), 0 < J → 2*a ≤ b*J → ∀ (s : Section S (p^(m+1)))
        (A : Type) (c : Atom (Arch.number k) (p^(m+1)) → A) (P : A → Prop),
        readout c P f → ∃ ε : ℝ, 0 < ε ∧
          ∃ᶠ x : ℕ in atTop, Dense c P s (jumps V) x B H a b J ε := by
  obtain ⟨B,H,a,b,hB,hH,ha,hb,hc⟩ := comparable f hz hs
  refine ⟨B,H,a,b,hB,hH,ha,hb, fun J hj hr s A c P hp' => ?_⟩
  refine positive_product hB hH ha hb hp' s _ hj hr ?_
  exact fun hd => h ((marked_criterion V hp.out (Nat.succ_pos m)).mpr
    ((hc J hj s (jumps V)).mpr hd))

def binary (f : Arch.number k →+* L) (a : Atom (Arch.number k) n) : Bool := decide (preferred n f a.1 a.2)

theorem read_binary (f : Arch.number k →+* L) (n : ℕ) :
    readout (binary (n := n) f) (· = true) f := by
  intro a
  simp [binary]

theorem dense_failure (V : AbVar k) (f : Arch.number k →+* L)
    {ζ : L} (hz : IsPrimitiveRoot ζ (p^(m+1)))
    (h : ¬ QuestionA V p (m+1)) :
    ∃ S : Finset (FinPlace (Arch.number k)), Regular (p^(m+1)) S ∧
      ∃ (s : Section S (p^(m+1))) (B J : ℕ) (H a b ε : ℝ),
        0 < B ∧ 0 < J ∧ 2 ≤ H ∧ 0 < a ∧ 0 < b ∧ 0 < ε ∧
        ∃ᶠ x : ℕ in atTop, Dense (binary f) (· = true) s (jumps V) x B H a b J ε := by
  have hn := pow_ne_zero (m+1) hp.out.ne_zero
  obtain ⟨S,hs⟩ := regular (Arch.number k) hn
  obtain ⟨s⟩ := section_exists hs.good hn
  obtain ⟨B,H,a,b,hB,hH,ha,hb,hc⟩ := obstruction V f hz hs h
  obtain ⟨J,hJ⟩ := exists_nat_gt (2*a/b)
  have hj : 0 < J := Nat.cast_pos.mp (lt_trans (by positivity) hJ)
  have hr := (div_lt_iff₀' hb).mp hJ
  obtain ⟨ε,he,hh⟩ := hc J hj hr.le s Bool _ _ (read_binary f _)
  exact ⟨S,hs,s,B,J,H,a,b,ε,hB,hj,hH,ha,hb,he,hh⟩

end Sampling
end MRField
#print axioms MRField.Sampling.obstruction
#print axioms MRField.Sampling.dense_failure
