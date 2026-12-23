import MRField.JointReduce

/-!
# A single local character for all the readings

The choice of marking is fixed before a history group or list of old
elements is specified. Reducing the common powering unit gives its
index in the torsor of local characters.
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


def indexMark (K : Type) [Field K] [NumberField K] [Algebra K L]
    (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) (hd : n ∣ m)
    (hc : Clear L r) (ht : ¬ r.val ∣ n) (w : ↥(ones L r)) :
    (ZMod n)ˣ ≃ Exact (w.val.comap (algebraMap K L)) m n :=
  (Symbols.marking hζ ht hn (NeZero.ne m) hd hc w (i := algebraMap K L) rfl).choose

omit [IsGalois K L] in
theorem indexMark_eval (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) (hd : n ∣ m)
    (hc : Clear L r) (ht : ¬ r.val ∣ n) (w : ↥(ones L r))
    (b : (ZMod n)ˣ) (a : Kˣ) (ha : isUnitAt (w.val.comap (algebraMap K L)) a) :
    Ray.symbol (indexMark K hζ hn hd hc ht w b).val a =
      evaluate hζ (algebraMap K L) (globalFrob hc w) a ^ b.val.val :=
  (Symbols.marking hζ ht hn (NeZero.ne m) hd hc w (i := algebraMap K L) rfl).choose_spec b a ha

def markOf (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) (hd : n ∣ m) (d : n ∣ N)
    (h : ∀ r ∉ R, Safe S t L n r) (s : Trial L G N R u z) : Draw K L m n R u z :=
  let hs := h _ (mem_segment.mp s.1.prop).2.2
  ⟨s.1,⟨_,downstairs s.2.1.prop⟩,indexMark K hζ hn hd hs.clear hs.tame s.2.1
    (ZMod.unitsMap d s.2.2.2)⟩

omit [Fintype G] [IsGalois K L] in
theorem reading_mark (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) (hd : n ∣ m)
    (d : n ∣ N) (h : ∀ r ∉ R, Safe S t L n r) (ha : ∀ j, Pole S (t j) (α j))
    (a : Avoid L R) (proj : G →* GroupOf I n)
    (he : proj.comp q = groupMap hζ (algebraMap K L) α) (s : Trial L G N R u z) :
    observed n α (atom (markOf hζ hn hd d h s)) = proj (traceOf q a s) := by
  rw [observed,← code_values (proj _)]
  refine congrArg (code n) (funext fun j => ?_)
  have hr := (mem.mp (downstairs (K := K) s.2.1.prop)).1
  have hu := (h _ (mem_segment.mp s.1.prop).2.2).units ha _ hr j
  unfold letterValues localValues atom markOf
  dsimp only
  rw [indexMark_eval _ _ _ _ _ _ _ _ hu,traceOf,rotate_read_map proj d Symbols.exponent,
    he,Frobenius.read,mul_comm (proj _)⁻¹,mul_assoc,inv_mul_cancel,mul_one]
  symm
  exact Units.val_pow_eq_pow_val _ _

end Sites
end MRField
#print axioms MRField.Sites.reading_mark
