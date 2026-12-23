import MRField.SiteDraw
import MRField.Rooms

/-!
# Letter counts on a prime interval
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


open Primes.Cells

abbrev Draw (K : Type) [Field K] [NumberField K] (L : IntermediateField ℚ ℂ)
    [NumberField L] [Algebra K L] (m n : ℕ) (R : Finset Nat.Primes) (u z : ℝ) :=
  Σ r : ↥(segment R u z), Σ v : ↥(sites K L r.val), Exact v.val m n

def atom (d : Draw K L m n R u z) : Atom K m :=
  ⟨d.2.1.val,d.2.2.val⟩

theorem atom_inj : Function.Injective (atom (K := K) (L := L) (m := m) (n := n)
    (R := R) (u := u) (z := z)) := by
  rintro ⟨⟨r,hr⟩,⟨v,hv⟩,⟨a,ha⟩⟩ ⟨⟨s,hs⟩,⟨w,hw⟩,⟨b,hb⟩⟩ h
  simp only [atom,Sigma.mk.injEq] at h
  rcases h with ⟨rfl,he⟩
  cases eq_of_heq he
  have eq : r = s := (mem.mp hv).1.symm.trans (mem.mp hw).1
  subst s
  rfl

def letterValues (α : I → Kˣ) (a : Atom K m) := localValues α a.2

theorem total (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) (hd : n ∣ m)
    (h : ∀ r ∉ R, Safe S t L n r) (ha : ∀ j, Pole S (t j) (α j))
    (f : (I → qbar) → ℝ) :
    observations (groupMap hζ (algebraMap K L) α) n (f ∘ values) R u z =
    coefficient K L I n *
      ∑ d : Draw K L m n R u z, f (letterValues α (atom d)) := by
  rw [observations,← sum_attach (segment R u z),attach_eq_univ,Fintype.sum_sigma,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [per_prime hζ hn hd (h _ (mem_segment.mp r.prop).2.2) ha f,
    ← sum_attach (sites K L r.val),attach_eq_univ,Fintype.sum_sigma]
  rfl

end Sites
end MRField
#print axioms MRField.Sites.total
