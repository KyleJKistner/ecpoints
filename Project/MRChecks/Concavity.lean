import MRChecks.Scores
import Mathlib.Order.Hom.Basic

/-!
# A constrained maximum over stable lattices

L is the lattice of stable full lattices, F is scaling by the
inverse uniformizer and U n is the upper bound at precision n.
Use unnormalized maxima m. Subtraction of m 0 gives the gains.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Concavity
open Finset

theorem combine {ι L : Type} [Lattice L] (S : Finset ι) (b : ι → L → ℕ)
    (h : ∀ i ∈ S, ∀ P Q, b i P + b i Q ≤ b i (P ⊓ Q) + b i (P ⊔ Q))
    (P Q : L) : (∑ i ∈ S, b i P) + (∑ i ∈ S, b i Q) ≤
      (∑ i ∈ S, b i (P ⊓ Q)) + (∑ i ∈ S, b i (P ⊔ Q)) := by
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum (fun i hi => h i hi P Q)

variable {L : Type} [Lattice L] (F : L ≃o L) (U : ℕ → L) (b : L → ℕ) (m : ℕ → ℕ)
    (expand : ∀ x, x ≤ F x) (step : ∀ n, U (n+1) = F (U n))
    (scale : ∀ x, b (F x) = b x)
    (cross : ∀ x y, b x + b y ≤ b (x ⊓ y) + b (x ⊔ y))
    (bound : ∀ n x, U 0 ≤ x → x ≤ U n → b x ≤ m n)
    (attain : ∀ n, ∃ x, U 0 ≤ x ∧ x ≤ U n ∧ b x = m n)

include expand step bound attain in
theorem increasing : Monotone m := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨x,hx,xt,h⟩ := attain n
  rw [← h]
  exact bound (n+1) x hx (xt.trans ((expand _).trans_eq (step n).symm))

include expand step scale cross bound attain in
theorem concave (n : ℕ) : m (n+2) + m n ≤ 2 * m (n+1) := by
  obtain ⟨P,hP,pT,hp⟩ := attain (n+2)
  obtain ⟨R,hR,rT,hr⟩ := attain n
  have low : b (P ⊓ F R) ≤ m (n+1) := by
    apply bound _ _ (le_inf hP (hR.trans (expand _)))
    rw [step]
    exact inf_le_right.trans (F.monotone rT)
  have high : b (P ⊔ F R) ≤ m (n+1) := by
    have lo : U 0 ≤ F.symm (P ⊔ F R) := by
      apply (F.le_symm_apply).mpr
      exact (F.monotone hR).trans le_sup_right
    have hi : F.symm (P ⊔ F R) ≤ U (n+1) := by
      apply (F.symm_apply_le).mpr
      rw [show F (U (n+1)) = U (n+2) from (step _).symm]
      apply sup_le pT
      exact (F.monotone rT).trans ((step n).symm.le.trans
        ((expand _).trans_eq (step _).symm))
    have v := bound (n+1) _ lo hi
    rwa [← scale (F.symm _),F.apply_symm_apply] at v
  have z := cross P (F R)
  rw [hp,scale,hr] at z
  omega

theorem slopes (m : ℕ → ℕ) (h : ∀ n, m (n+2) + m n ≤ 2 * m (n+1)) (n : ℕ) :
    m (n+2) - m (n+1) ≤ m (n+1) - m n := by
  have := h n
  omega

theorem flat (m : ℕ → ℕ) (hm : Monotone m)
    (h : ∀ n, m (n+2) + m n ≤ 2 * m (n+1)) (first : m 1 = m 0) (n : ℕ) :
    m n = m 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => exact first
    | succ n =>
      change m (n+2) = m 0
      have := h n
      have := hm (Nat.zero_le n)
      have := hm (Nat.zero_le (n+2))
      omega

end MRChecks.Concavity
#print axioms MRChecks.Concavity.concave
#print axioms MRChecks.Concavity.flat
