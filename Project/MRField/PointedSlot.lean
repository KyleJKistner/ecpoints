import MRField.MarkedCounts
import MRField.BalancedFibres

/-!
# Coupling of a whole finite history with a genuine prime option

The lift is exactly uniform over letters. A single group element
controls every finite test and all outgoing Kummer symbols at once.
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
variable {G : Type} [Group G] [Fintype G] {N : ℕ} [NeZero N]
  {H W U : ℝ} {i j J : ℕ} {q : GK L →* G}
  {A : Type} {c : Atom K m → A} {b : A}


abbrev Trials (L : IntermediateField ℚ ℂ) [NumberField L] (G : Type)
    (N : ℕ) (R : Finset Nat.Primes) (U : ℝ) (i j : ℕ) :=
  Trial L G N R (log (endpt U i j)) (log (endpt U i (j+1)))

def slotOf (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) (hd : n ∣ m)
    (d : n ∣ N) (h : ∀ r ∉ R, Safe S t L n r)
    (hu : 0 < U) (hb : ∀ a, c a = b ↔ cleanLetter L n a)
    (hs : ∀ v ∈ S, v.resPrime ∈ R)
    (he : ∀ a : Atom K m, tag c U i a = Sum.inr (j,b) → good S a → a.1.resPrime ∉ R)
    (s : Trials L G N R U i j) : Opening c S U i j b :=
  optionEquiv hu i j hb hs he (markOf hζ hn hd d h s)

variable [Fintype (Opening c S U i j b)]

omit [Fintype I] in
theorem mass_slot (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) (hd : n ∣ m)
    (d : n ∣ N) (h : ∀ r ∉ R, Safe S t L n r)
    (hu : 0 < U) (hb : ∀ a, c a = b ↔ cleanLetter L n a)
    (hs : ∀ v ∈ S, v.resPrime ∈ R)
    (he : ∀ a : Atom K m, tag c U i a = Sum.inr (j,b) → good S a → a.1.resPrime ∉ R) :
    EqualMass (slotOf (G := G) hζ hn hd d h hu hb hs he) (mult K L G N n) := by
  have e : EqualMass (markOf (G := G) (u := log (endpt U i j))
      (z := log (endpt U i (j+1))) hζ hn hd d h) (mult K L G N n) :=
    ⟨mult_pos,count_mark hζ hn hd d h⟩
  exact e.equiv (optionEquiv hu i j hb hs he)

theorem pointed_law (hq : IsLocallyConstant q) (sur : Function.Surjective q)
    (hexp : ∀ g : G, g ^ N = 1) (hg : (Fintype.card G : ℝ) ≤ W^i)
    {M : IntermediateField ℚ ℂ} [NumberField M] (hm : Corresponds q ⊥ M)
    (a : Avoid M R) (hr : primeCost R ≤ W^i) (hr' : (R.card : ℝ) ≤ W^i)
    (hu : 0 < U) (hy : edge H (i/J) ≤ U) (est : Estimate L N H W J i) (j : ℕ) :
    Law (traceOf q (a.below hm.1) : Trials L G N R U i j → G) (endpt U i j)
      (width i) (rate N) := by
  have hh := joint_law hq sur hexp hg hm a hr hr' (hy.trans (lower hu i j)) est
  rw [← Cells.step] at hh
  exact hh

omit [Fintype G] [Fintype (Opening c S U i j b)] in
theorem joint_reading (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) (hd : n ∣ m)
    (d : n ∣ N) (h : ∀ r ∉ R, Safe S t L n r)
    (hu : 0 < U) (hb : ∀ a, c a = b ↔ cleanLetter L n a)
    (hs : ∀ v ∈ S, v.resPrime ∈ R)
    (he : ∀ a : Atom K m, tag c U i a = Sum.inr (j,b) → good S a → a.1.resPrime ∉ R)
    (ha : ∀ j, Pole S (t j) (α j))
    (a : Avoid L R) (proj : G →* GroupOf I n)
    (hp : proj.comp q = groupMap hζ (algebraMap K L) α)
    (s : Trials L G N R U i j) :
    atSlot n α (slotOf hζ hn hd d h hu hb hs he s) = proj (traceOf q a s) :=
  reading_mark hζ hn hd d h ha a proj hp s

end Sites
end MRField
#print axioms MRField.Sites.mass_slot
#print axioms MRField.Sites.pointed_law
#print axioms MRField.Sites.joint_reading
