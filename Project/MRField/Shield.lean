import MRField.HistoryLaw
import MRField.SplitType

/-!
# Preserving the option space when excluding ramification

The support can include multiple alternatives belonging to other
intervals. It must leave every eligible option in the tested interval.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical


namespace Auxiliary
open Local Place Finset IntermediateField Frobenius
variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {n : ℕ} [NeZero n] {F : Finset Kˣ} {r : Nat.Primes}

variable {ζ : L} {S : Finset (FinPlace K)} {u : Set Nat.Primes}
open Ray

open Primes Prime.PIT
variable {h : K ≤ L} {v : FinPlace K}

open Primes.Cells Sites Euler Ray Symbols
variable {A : Type} (s : Setup h n) {c : Atom K n → A}
  {U X a b : ℝ} {i j J : ℕ} {I : Type} [Fintype I]
  {t : I → FinPlace K} {α : I → Kˣ}

variable {s} {G : Type} [Group G] [Fintype G] {N : ℕ} [NeZero N]
  {R : Finset Nat.Primes} {C : ℝ} {ρ : GK L →* G}


structure Shield (s : Setup h n) (c : Atom K n → A) (t : I → FinPlace K)
    (R : Finset Nat.Primes) (U X : ℝ) (i j : ℕ) : Prop where
  contains : exclude s.S t ∅ ⊆ R
  cap : ∀ r ∈ R, (r.val:ℝ) ≤ max U (2*X)
  untouched : ∀ w : Opening (kind s c) s.S U i j none, w.val.1.resPrime ∉ R

theorem Shield.safe (d : Shield s c t R U X i j) :
    ∀ r ∉ R, Safe s.S t L n r := by
  let _ := incAlg h
  have := s.gal
  have := galoisRel h
  intro r hr
  exact safety t s.safe s.fixed.regular.tame r (fun e => hr (d.contains e))

theorem Shield.old (s : Setup h n) (c : Atom K n → A) (ho : Other s.S t U X i j)
    (hu : 1 ≤ U) (hv : ∀ v ∈ s.S, (v.resPrime.val:ℝ) ≤ U) :
    Shield s c t (exclude s.S t ∅) U X i j := by
  refine ⟨Subset.rfl,?_,?_⟩
  · intro r hr
    simp only [exclude,empty_union,mem_union,mem_image] at hr
    rcases hr with ⟨v,hv',rfl⟩|⟨u,_,rfl⟩
    · exact le_max_of_le_left (hv _ hv')
    · exact le_max_of_le_right ((q_base _).trans (ho.small u))
  let _ := incAlg h
  have := s.gal
  have := galoisRel h
  exact fun w => ho.free (zero_lt_one.trans_le hu) (by simp) hv (kind_iff s) _ w.prop.1

theorem Shield.union {I' : Type} [Fintype I'] {t' : I' → FinPlace K}
    {R' : Finset Nat.Primes} (d : Shield s c t R U X i j)
    (e : Shield s c t' R' U X i j) : Shield s c t (R ∪ R') U X i j := by
  refine ⟨d.contains.trans subset_union_left,?_,?_⟩
  · exact fun r hr => (mem_union.mp hr).elim (d.cap r) (e.cap r)
  · exact fun w hw => (mem_union.mp hw).elim (d.untouched w) (e.untouched w)

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.Shield.old
