import MRField.SplitType

/-!
# An arithmetic experiment extracted from a putative positive density of rank growth

Each size has an actual product of local characters with a positive
fraction of matched point towers. The estimates apply to every choice of
the other coordinates, including the frozen ones.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m n : ℕ} [hp : Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {E : Character k → Prop}

structure Experiment (s : Setup h n) (c : Atom (Arch.number k) n → A)
    (E : Character k → Prop) (x : ℕ) (U a b : ℝ) (i J : ℕ) (ε : ℝ) where
  ν : Hecke (Arch.number k)
  fixed : ν ∈ allowed s.S n
  T : Finset (Key (Arch.number k) n (Kind A))
  ready : Ready Auxiliary.split U x a b i J T
  degrees : SimplePlaces (kind s c) s.S U i T
  options : ∀ t : T, Nonempty (Word.option (tag (kind s c) U i) (good s.S) t.val) ∧
      Finite (Word.option (tag (kind s c) U i) (good s.S) t.val)
  density : ε * Nat.card (Box (kind s c) s.S U i T) <
    (Nat.card {z : Box (kind s c) s.S U i T //
      target s.s E x (realize (kind s c) s.S U i ν ready.uniq z).val} : ℝ)
  scale : Scale s.S L n U x a i

def persists (s : Setup h n) (c : Atom (Arch.number k) n → A)
    (E : Character k → Prop) (B : ℕ) (H a b : ℝ) (J : ℕ) (ε : ℝ) :=
  ∃ᶠ x : ℕ in atTop, Nonempty (Experiment s c E x
    (threshold H (steps H B x) J) a b (steps H B x) J ε)

theorem promote (s : Setup h n) (c : Atom (Arch.number k) n → A)
    (hh : 2 ≤ H) (ha : 0 < a) (hj : 0 < J) (hB : 0 < B)
    (hw : Wide L n H J)
    (hd : ∃ᶠ x : ℕ in atTop, StrongBox (kind s c) Auxiliary.split s.s E x B H a b J ε) :
    persists s c E B H a b J ε := by
  letI := incAlg h
  haveI := s.gal
  haveI := galoisRel h
  apply (hd.and_eventually (scales s.S hh hj hB ha hw)).mono
  rintro x ⟨⟨ν,hν,T,hr,hd,ho,h⟩,hs⟩
  exact ⟨⟨ν,hν,T,hr,hd,ho,h,hs⟩⟩

open SAV
def scenario (V : AbVar k) (p m : ℕ) [Fact p.Prime]
    (s : Setup h (p^(m+1))) : Prop :=
  ∃ l < m+1, ∃ (B : ℕ) (H a b : ℝ), 0 < B ∧ 2 ≤ H ∧ 0 < a ∧ 0 < b ∧
    ∀ (J : ℕ), 0 < J → 2*a ≤ b*J →
      ∀ (A : Type) (c : Atom (Arch.number k) (p^(m+1)) → A),
        ∃ ε : ℝ, 0 < ε ∧ persists s c (atLayer V p l (m+1)) B H a b J ε

theorem forced (V : AbVar k) (s : Setup h (p^(m+1)))
    (hw : ∀ H : ℝ, 2 ≤ H → ∀ J : ℕ, 0 < J → Wide L (p^(m+1)) H J)
    (hf : ¬ QuestionA V p (m+1)) : scenario V p m s := by
  obtain ⟨l,hl,B,H,a,b,hB,hh,ha,hb,h₀⟩ :=
    strong_failure V (inc h) s.primitive s.fixed.regular hf
  refine ⟨l,hl,B,H,a,b,hB,hh,ha,hb,fun J hj hr A c => ?_⟩
  obtain ⟨ε,he,hd⟩ := h₀ J hj hr s.s _ (kind s c) Auxiliary.split
    (reads s) (Auxiliary.degree s)
  exact ⟨ε,he,promote s c hh ha hj hB (hw _ hh _ hj) hd⟩

end Sampling
end MRField
#print axioms MRField.Sampling.forced
