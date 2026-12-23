import MRField.Transfer
import MRChecks.Windows

/-!
# Finitely many forbidden precisions

The drops of the first-digit images can be fed directly to the
finite-window argument in MRChecks.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

namespace LiftGap
open MRChecks.Windows
variable {M : Type} [AddCommGroup M] (D : AddMonoid.End M)

def changes := {i : ℕ | digits D (i+1) < digits D i}

theorem in_ker (i : ℕ) : digits D i ≤ D.ker := fun x hx => ((mem D i x).mp hx).1

variable [Finite D.ker]

instance finite_digits (i : ℕ) : Finite (digits D i) :=
  Finite.of_injective (AddSubgroup.inclusion (in_ker D i)) (AddSubgroup.inclusion_injective _)

theorem changed (i : ℕ) (hi : i ∈ changes D) :
    Nat.card (digits D (i+1)) < Nat.card (digits D i) :=
  AddSubgroup.card_lt_of_lt hi

theorem inj : Set.InjOn (fun i => Nat.card (digits D (i+1))) (changes D) := by
  have s (i j : ℕ) (ij : i < j) (hj : j ∈ changes D) :
      Nat.card (digits D (j+1)) < Nat.card (digits D (i+1)) :=
    (changed D j hj).trans_le (AddSubgroup.card_le_of_le (decreasing D ij))
  intro i hi j hj eq
  rcases lt_trichotomy i j with h|h|h
  · exact ((s _ _ h hj).ne eq.symm).elim
  · exact h
  · exact ((s _ _ h hi).ne eq).elim

theorem maps : Set.MapsTo (fun i => Nat.card (digits D (i+1))) (changes D)
    (Finset.range (Nat.card D.ker) : Set ℕ) :=
  fun i hi => Finset.mem_range.mpr <|
    (changed D i hi).trans_le (AddSubgroup.card_le_of_le (in_ker D i))

theorem few : (changes D).Finite :=
  Set.Finite.of_injOn (maps D) (inj D) (Finset.finite_toSet _)

def lengths := (few D).toFinset.image (·+1)

theorem bound : (lengths D).card ≤ Nat.card D.ker := by
  refine Finset.card_image_le.trans ?_
  have b := Set.ncard_le_ncard_of_injOn _ (maps D) (inj D) (Finset.finite_toSet _)
  simpa only [Set.ncard_coe_finset,Finset.card_range,Set.ncard_eq_toFinset_card _ (few D)] using b

theorem plateau {b N : ℕ} (h : free (lengths D) b N) :
    digits D b ≤ digits D (N-1) := by
  by_cases ht : N - 1 ≤ b
  · exact decreasing D ht
  suffices ∀ k : ℕ, b ≤ k → k < N → digits D b ≤ digits D k from this _ (by omega) (by omega)
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ k hk ih =>
    intro he
    apply le_trans (ih (by omega))
    by_contra bad
    have hc : k ∈ changes D := lt_of_le_not_ge (decreasing D (Nat.le_succ _)) bad
    have hl : k+1 ∈ lengths D := Finset.mem_image.mpr
      ⟨k,(few D).mem_toFinset.mpr hc,rfl⟩
    have := h _ hl
    omega

theorem across {U : Type} [AddCommGroup U] {E : AddMonoid.End U}
    {l b N n : ℕ} (h : free (lengths D) b N) (c : Compare D E l)
    (hb : b+l ≤ n) (hn : n ≤ N) (x : U) (hx : (E ^ n) x = 0) :
    ∃ y, (E ^ (N-l)) y = 0 ∧ (E ^ (N-n+b)) y = (E ^ (b+l)) x :=
  transfer (plateau D h) c hb hn x hx

end LiftGap
end MRField
#print axioms MRField.LiftGap.across
#print axioms MRField.LiftGap.bound
