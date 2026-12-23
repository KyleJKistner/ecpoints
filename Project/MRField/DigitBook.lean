import MRField.FaceWord
import MRField.FaceHull
import MRField.OrbitLetters

/-! # A finite alphabet holding the pairs for every constituent and every shift -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace MRField.FinitePair
open MRChecks MRChecks.Power MRChecks.Scored Submodule Arrays
open scoped Classical
variable {k l colors n : ℕ} {R G Γ I : Type} [CommRing R] {π : R}
    {M N : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (M i)] [∀ i, Module R (N i)]
    {X : Fin k → Type}


abbrev Book (π : R) (l colors : ℕ) (M N : I → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (M i)] [∀ i, Module R (N i)] :=
  ∀ i, Fin colors → Letters π l (M i) (N i)

theorem book_finite [Finite I] [∀ i, Finite (Digit π l (M i))]
    [∀ i, Finite (Digit π l (N i))] : Finite (Book π l colors M N) := by
  unfold Book Letters
  infer_instance

def ledger (k colors : ℕ) (i : I) [Finite (M i ⧸ multiples π l (M i))]
    [Finite (N i ⧸ multiples π l (N i))] :
    Data π l k colors (Book π l colors M N) (M i) (N i) :=
  fromDigits π l fun c _ v => v i c

def record (π : R) (l colors : ℕ) (M N : I → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (M i)] [∀ i, Module R (N i)]
    (x : ∀ i, Fin colors → (∀ j, X j) → G → M i)
    (y : ∀ i, Fin colors → (∀ j, X j) → G → N i)
    (paint : (∀ j, X j) → Γ) (test : ℕ → List (Sigma X) → Bool) :
    Marking X Γ (Book π l colors M N) where
  paint := paint
  blank := fun _ _ => ∅
  value H z w i c := word π l (x i c) (y i c) H z w
  test := test

variable (i : I) [Finite (M i ⧸ multiples π l (M i))]
    [Finite (N i ⧸ multiples π l (N i))]
    (x : ∀ i, Fin colors → (∀ j, X j) → G → M i)
    (y : ∀ i, Fin colors → (∀ j, X j) → G → N i)
    (paint : (∀ j, X j) → Γ) (test : ℕ → List (Sigma X) → Bool)
local notation "m₀" => record π l colors M N x y paint test
local notation "D" => ledger (π := π) (l := l) (M := M) (N := N) k colors i

theorem ledger_bound {u : ℕ} (a : Nat.card (M i ⧸ multiples π l (M i)) ≤ u)
    (b : Nat.card (N i ⧸ multiples π l (N i)) ≤ u) :
    colors * (D).left.grade.cap + colors * (D).right.grade.cap ≤ colors*u + colors*u :=
  Nat.add_le_add (Nat.mul_le_mul_left _ a) (Nat.mul_le_mul_left _ b)

theorem record_at (c : Fin colors) (z : ∀ j, X j)
    (a : regular π (M i)) (b : regular π (N i)) :
    (D).pairs c ∅ ((m₀).value ∅ z (fun j => z j.val)) =
      decode (encode π l (x i c z) (y i c z)) := by
  change decode (word π l (x i c) (y i c) ∅ z (fun j => z j.val)) = _
  rw [word,zero_face a,zero_face b]

theorem record_on (c : Fin colors) (z : Sampling.Uniform.Grid X 2)
    (H : Finset (Fin k)) (u : G → M i) (v : G → N i)
    (a : coefficient π (x i c) H (Sequence.node z ∅) (fun j => z j.val 1) = u)
    (b : coefficient π (y i c) H (Sequence.node z ∅) (fun j => z j.val 1) = v) :
    (D).pairs c H (Sequence.faceValue (m₀) z H) = decode (encode π l u v) := by
  change decode (word π l (x i c) (y i c) H (Sequence.node z ∅) (fun j => z j.val 1)) = _
  rw [word,a,b]

end MRField.FinitePair
#print axioms MRField.FinitePair.book_finite
#print axioms MRField.FinitePair.ledger_bound
#print axioms MRField.FinitePair.record_at
#print axioms MRField.FinitePair.record_on
