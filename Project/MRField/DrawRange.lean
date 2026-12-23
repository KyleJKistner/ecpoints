import MRField.Draw

/-!
# Exact support of the degree-one letter distribution
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sites
open Local Prime.PIT Place Primes Finset Ray
variable {K : Type} [Field K] [NumberField K]
  {L : IntermediateField ℚ ℂ} [NumberField L] [Algebra K L] [IsGalois K L]
  {v : FinPlace K} {r : Nat.Primes} {w : FinPlace L}

open Symbols Frobenius CyclicTests Real
open OAI.NumberTheory.RankCircuits.PNT
variable {I : Type} [Fintype I] {m n : ℕ} [NeZero m] [NeZero n]
  {ζ : L} {S : Finset (FinPlace K)} {t : I → FinPlace K} {α : I → Kˣ}
  {R : Finset Nat.Primes} {u z Y δ : ℝ}


open Primes.Cells Euler
variable {A : Type} {c : Atom K m → A} {U : ℝ} {i j : ℕ} {b : A}

theorem low (h : aboveOne (algebraMap K L) v) : v.f = 1 := by
  obtain ⟨w,rfl,hw⟩ := h
  exact Primes.downstairs _ w hw

theorem norm_one (h : v.f = 1) : q v = v.resPrime.val := by
  rw [q,v.absNorm_eq,h,pow_one]

def cleanLetter (L : IntermediateField ℚ ℂ) [NumberField L] [Algebra K L]
    (n : ℕ) (a : Atom K m) := aboveOne (algebraMap K L) a.1 ∧ orderOf a.2.val.val = n

def inRange (L : IntermediateField ℚ ℂ) [NumberField L] [Algebra K L]
    (n : ℕ) (R : Finset Nat.Primes) (u z : ℝ) (a : Atom K m) :=
  cleanLetter L n a ∧ u < log (q a.1) ∧ log (q a.1) ≤ z ∧ a.1.resPrime ∉ R

theorem range_iff (a : Atom K m) :
    a ∈ Set.range (atom (L := L) (n := n) (R := R) (u := u) (z := z)) ↔
      inRange L n R u z a := by
  constructor
  · rintro ⟨⟨r,v,x⟩,rfl⟩
    obtain ⟨hr,hv⟩ := mem.mp v.prop
    have hs := mem_segment.mp r.prop
    refine ⟨⟨hv,x.prop⟩,?_⟩
    change u < log (q v.val) ∧ log (q v.val) ≤ z ∧ v.val.resPrime ∉ R
    rw [norm_one (low hv),hr]
    exact hs
  · rintro ⟨⟨ha,he⟩,h₁,h₂,hr⟩
    rw [norm_one (low ha)] at h₁ h₂
    refine ⟨⟨⟨a.1.resPrime,mem_segment.mpr ⟨h₁,h₂,hr⟩⟩,⟨a.1,mem.mpr ⟨rfl,ha⟩⟩,
      ⟨a.2,he⟩⟩,rfl⟩

theorem inRange_iff (a : Atom K m) {X : ℝ} (hy : 0 < Y) (hx : 0 < X) :
    inRange L n R (log Y) (log X) a ↔
      cleanLetter L n a ∧ Y < q a.1 ∧ q a.1 ≤ X ∧ a.1.resPrime ∉ R := by
  have hp := lt_trans zero_lt_one (large a.1)
  rw [inRange,log_lt_log_iff hy hp,log_le_log_iff hp hx]

theorem lower (hu : 0 < U) (i j : ℕ) : U ≤ endpt U i j := by
  have h := (grows (i := i) hu).monotone (Nat.zero_le j)
  simpa only [endpt,pow_zero,mul_one] using h

theorem option_iff (hu : 0 < U) (i j : ℕ)
    (hb : ∀ a, c a = b ↔ cleanLetter L n a)
    (hs : ∀ v ∈ S, v.resPrime ∈ R)
    (he : ∀ a : Atom K m, tag c U i a = Sum.inr (j,b) → good S a → a.1.resPrime ∉ R)
    (a : Atom K m) :
    a ∈ Set.range (atom (L := L) (n := n) (R := R) (u := log (endpt U i j))
      (z := log (endpt U i (j+1)))) ↔ tag c U i a = Sum.inr (j,b) ∧ good S a := by
  rw [range_iff,inRange_iff _ (hu.trans_le (lower hu i j)) (hu.trans_le (lower hu i (j+1)))]
  constructor
  · rintro ⟨ha,h₀,h₁,hr⟩
    exact ⟨(options c hu i j b a).mpr ⟨h₀,h₁,(hb _).mpr ha⟩,fun e => hr (hs _ e)⟩
  · rintro ⟨ht,hg⟩
    obtain ⟨h₀,h₁,hb'⟩ := (options c hu i j b a).mp ht
    exact ⟨(hb _).mp hb',h₀,h₁,he _ ht hg⟩

def optionEquiv (hu : 0 < U) (i j : ℕ)
    (hb : ∀ a, c a = b ↔ cleanLetter L n a)
    (hs : ∀ v ∈ S, v.resPrime ∈ R)
    (he : ∀ a : Atom K m, tag c U i a = Sum.inr (j,b) → good S a → a.1.resPrime ∉ R) :
    Draw K L m n R (log (endpt U i j)) (log (endpt U i (j+1))) ≃
      Word.option (tag c U i) (good S) (Sum.inr (j,b)) :=
  (Equiv.ofInjective atom atom_inj).trans (Equiv.subtypeEquiv (Equiv.refl _)
    (option_iff hu i j hb hs he))

end Sites
end MRField
#print axioms MRField.Sites.optionEquiv
