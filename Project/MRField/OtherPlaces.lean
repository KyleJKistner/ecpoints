import MRField.DrawRange
import MRField.SupplyKey

/-!
# The other positions of a box

A moving place cannot lie above the residue prime of an older place.
This holds even when some frozen places have high residue degree.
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

variable {X a₀ b₀ : ℝ} {J : ℕ} {P : A → Prop} {T : Finset (Key K m A)}

structure Other (S : Finset (FinPlace K)) (t : I → FinPlace K)
    (U X : ℝ) (i j : ℕ) : Prop where
  inj : Function.Injective t
  out : ∀ d, t d ∉ S
  small : ∀ d, q (t d) ≤ 2*X
  degree : ∀ d, U < q (t d) → (t d).f = 1
  diff : ∀ d, room U i (t d) ≠ Sum.inr j

theorem Other.distinct (h : Other S t U X i j)
    (hv : v.f = 1) (hu : U < q v) (hvj : bin U i (q v) = j) (d : I) :
    (t d).resPrime ≠ v.resPrime := by
  intro he
  have hq := (q_base (t d))
  rw [he,← norm_one hv] at hq
  have hx := hu.trans_le hq
  apply h.diff d
  rw [room,ite_eq_left hx,norm_one (h.degree d hx),he,← norm_one hv,hvj]

theorem Other.free (h : Other S t U X i j)
    (hu : 0 < U) (hR : ∀ r ∈ R, (r.val : ℝ) ≤ U)
    (hs : ∀ v ∈ S, (v.resPrime.val : ℝ) ≤ U)
    (hb : ∀ a, c a = b ↔ cleanLetter L n a)
    (a : Atom K m) (ha : tag c U i a = Sum.inr (j,b)) :
    a.1.resPrime ∉ exclude S t R := by
  obtain ⟨hl,hh,hx⟩ := (options c hu _ _ _ _).mp ha
  obtain ⟨hv,hj⟩ := (bin_iff hu).mpr ⟨hl,hh⟩
  have h₁ := low ((hb _).mp hx).1
  have h₂ := hv
  rw [norm_one h₁] at h₂
  simp only [exclude,mem_union,mem_image]
  rintro ((hr|⟨v,hv',he⟩)|⟨d,_,he⟩)
  · exact h₂.not_ge (hR _ hr)
  · exact h₂.not_ge (he ▸ hs v hv')
  · exact h.distinct h₁ hv hj d he

theorem reserve (v : FinPlace K) (hv : v ∈ S) : v.resPrime ∈ exclude S t R :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hv))

theorem cap (hu : 1 ≤ U) (h : Ready P U X a₀ b₀ i J T)
    {a : Atom K m} (ha : tag c U i a ∈ T) : q a.1 ≤ 2*X := by
  have hp := zero_lt_one.trans_le hu
  have hl (y : Key K m A) : 1 ≤ value U i y := by
    rcases y with a|⟨j,_⟩
    · exact (large _).le
    · exact hu.trans (lower hp _ _)
  have hc := val_mem hl ha
  rw [tag_value] at hc
  exact (amount hp i _).1.trans (hc.trans h.cost)

theorem prepare (hu : 1 ≤ U) (h : Ready P U X a₀ b₀ i J T)
    (hd : ∀ y : T, ∀ w : Word.option (tag c U i) (good S) y.val, U < q w.val.1 → w.val.1.f = 1)
    (ht : Sum.inr (j,b) ∈ T) (d : I → T) (hi : Function.Injective d)
    (he : ∀ e, (d e).val ≠ Sum.inr (j,b))
    (w : ∀ e, Word.option (tag c U i) (good S) (d e).val) :
    Other S (fun e => (w e).val.1) U X i j := by
  have hs (e : I) : slot (d e).val = room U i (w e).val.1 :=
    congrArg slot (w e).prop.1.symm |>.trans (tag_slot _ _ _ _)
  refine ⟨?_,fun e => (w e).prop.2,fun e => cap (c := c) (a := (w e).val) hu h
    ((w e).prop.1.symm ▸ (d e).prop),fun e => hd _ (w e),?_⟩
  · intro e e' h'
    apply hi
    apply Subtype.ext
    apply h.uniq (d e).prop (d e').prop
    rw [hs,hs]
    exact congrArg (room U i) h'
  · intro e h'
    exact he e (h.uniq (d e).prop ht ((hs e).trans h'))

end Sites
end MRField
#print axioms MRField.Sites.Other.free
#print axioms MRField.Sites.prepare
