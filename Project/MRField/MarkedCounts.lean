import MRField.MarkedTrial

/-!
# Exact marginal counts for the pointed experiment

The count is independent of the local character even when the history
contains a larger cyclotomic level and noncommuting observations.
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


def mult (K : Type) [Field K] (L : IntermediateField ℚ ℂ) [Algebra K L]
    (G : Type) [Fintype G] (N n : ℕ) [NeZero N] [NeZero n] : ℝ :=
  Fintype.card G * (Fintype.card (ZMod N)ˣ : ℝ) / Fintype.card (ZMod n)ˣ *
    Module.finrank K L

omit [IsGalois K L] [Group G] in
theorem mult_pos [Nonempty G] : 0 < mult K L G N n := by
  have : 0 < Module.finrank K L := Module.finrank_pos
  unfold mult
  positivity

def letterSum (n : ℕ) (f : Atom K m → ℝ) (v : FinPlace K) : ℝ :=
  ∑ a : Exact v m n, f ⟨v,a.val⟩

omit [Group G] in
theorem count_place (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) (hd : n ∣ m)
    (d : n ∣ N) (hc : Clear L r) (ht : ¬ r.val ∣ n) (f : Atom K m → ℝ) :
    (∑ w : ↥(ones L r), ∑ _ : G, ∑ a : (ZMod N)ˣ,
      f ⟨w.val.comap (algebraMap K L),
        (indexMark K hζ hn hd hc ht w (ZMod.unitsMap d a)).val⟩) =
      mult K L G N n * ∑ v ∈ sites K L r, letterSum n f v := by
  have aux (w : ↥(ones L r)) :
      (∑ a : (ZMod N)ˣ, f ⟨w.val.comap (algebraMap K L),
        (indexMark K hζ hn hd hc ht w (ZMod.unitsMap d a)).val⟩) =
        (Fintype.card (ZMod N)ˣ : ℝ) / Fintype.card (ZMod n)ˣ *
          letterSum n f (w.val.comap (algebraMap K L)) := by
    rw [letterSum,← (indexMark K hζ hn hd hc ht w).sum_comp]
    exact uniform_sum _ (ZMod.unitsMap_surjective d)
      (fun b => f ⟨_,(indexMark K hζ hn hd hc ht w b).val⟩)
  simp_rw [aux,sum_const,card_univ,nsmul_eq_mul]
  rw [← mul_sum,← mul_sum]
  have he := sum_attach (ones L r) (fun w => letterSum n f (w.comap (algebraMap K L)))
  rw [attach_eq_univ] at he
  rw [he,down_sum hc,mult]
  ring

omit [Group G] [Fintype I] in
theorem count_atom (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) (hd : n ∣ m)
    (d : n ∣ N) (h : ∀ r ∉ R, Safe S t L n r) (f : Atom K m → ℝ) :
    (∑ s : Trial L G N R u z, f (atom (markOf hζ hn hd d h s))) =
      mult K L G N n * ∑ a : Draw K L m n R u z, f (atom a) := by
  rw [Fintype.sum_sigma,Fintype.sum_sigma,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have ht := h _ (mem_segment.mp r.prop).2.2
  simp_rw [Fintype.sum_prod_type]
  rw [Fintype.sum_sigma]
  refine (count_place (G := G) hζ hn hd d ht.clear ht.tame f).trans ?_
  rw [← sum_attach (sites K L r.val),attach_eq_univ]
  rfl

omit [Group G] [Fintype I] in
theorem count_mark (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) (hd : n ∣ m)
    (d : n ∣ N) (h : ∀ r ∉ R, Safe S t L n r) (f : Draw K L m n R u z → ℝ) :
    (∑ s : Trial L G N R u z, f (markOf hζ hn hd d h s)) =
      mult K L G N n * ∑ a, f a := by
  have ht := count_atom (u := u) (z := z) (G := G) hζ hn hd d h
    (Function.extend atom f 0)
  simp only [atom_inj.extend_apply] at ht
  exact ht

end Sites
end MRField
#print axioms MRField.Sites.count_mark
