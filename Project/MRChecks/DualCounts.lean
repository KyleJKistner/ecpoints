import MRChecks.Residual
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Cancellation in the Greenberg--Wiles count

This uses the finite local order formula and the equality of total
dimensions as inputs. Global invariants can be nontrivial. The two
rational summands need not be isomorphic to one another.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.DualCounts
open Finset MRChecks.Residual

variable {D S T : Type} [AddCommGroup D] [AddCommGroup S] [AddCommGroup T]

theorem kernel_quotient [Finite D] (f : D →+ D) :
    Nat.card (D ⧸ f.range) = Nat.card f.ker := by
  have h := count_map f
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range,mul_comm _ (Nat.card f.range)] at h
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h

/-- f represents multiplication by the given uniformizer power on the
finite invariant group. The surjection is the map in the global sequence. -/
structure Sequence (D S T : Type) [AddCommGroup D] [AddCommGroup S] [AddCommGroup T] where
  f : D →+ D
  surj : S →+ T
  onto : Function.Surjective surj
  exactness : (D ⧸ f.range) ≃+ surj.ker

theorem levels [Finite D] (h : Sequence D S T) :
    Nat.card S = Nat.card T * Nat.card h.f.ker := by
  have ker : Nat.card h.surj.ker = Nat.card h.f.ker :=
    (Nat.card_congr h.exactness.toEquiv).symm.trans (kernel_quotient h.f)
  have ran : Nat.card h.surj.range = Nat.card T := by
    rw [AddMonoidHom.range_eq_top.mpr h.onto]
    exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
  rw [count_map h.surj,ker,ran]

variable {P I : Type} [Fintype P] [Fintype I]

theorem local_product (p n : ℕ) (d : P → ℕ) (h : I → ℕ)
    (a L : P → ℕ) (dimensions : ∑ v, d v = ∑ v, h v)
    (order : ∀ v, L v = a v * p^(n * d v)) :
    ∏ v, L v = (∏ v, a v) * ∏ v, p^(n * h v) := by
  simp only [order,prod_mul_distrib,Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,dimensions]

variable {D' S' T' : Type} [AddCommGroup D'] [AddCommGroup S'] [AddCommGroup T']

theorem equal [Finite D] [Finite D'] (u : Sequence D S T) (v : Sequence D' S' T')
    (p n : ℕ) (hp : 0 < p) (d : P → ℕ) (h : I → ℕ)
    (a L : P → ℕ) (pos : ∀ v, 0 < a v) (dimensions : ∑ v, d v = ∑ v, h v)
    (order : ∀ v, L v = a v * p^(n * d v))
    (gw : Nat.card S * Nat.card v.f.ker * ((∏ i, a i) * ∏ i, p^(n * h i)) =
      Nat.card S' * Nat.card u.f.ker * ∏ i, L i) :
    Nat.card T = Nat.card T' := by
  rw [local_product p n d h a L dimensions order,levels u,levels v] at gw
  have q : 0 < (∏ i, a i) * ∏ i, p^(n * h i) :=
    Nat.mul_pos (Finset.prod_pos (fun i _ => pos i))
      (Finset.prod_pos (fun _ _ => Nat.pow_pos hp))
  have e := Nat.eq_of_mul_eq_mul_right q gw
  rw [mul_right_comm (Nat.card T')] at e
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (Nat.eq_of_mul_eq_mul_right Nat.card_pos e)

/-- The sizes of the kernels at all levels already determine the
corank; the finite factors give a constant contribution above a cutoff. -/
theorem corank (p r r' u v N : ℕ) (hp : 1 < p)
    (h : ∀ n, N ≤ n → p^(n*r+u) = p^(n*r'+v)) : r = r' := by
  have e := Nat.pow_right_injective hp (h N le_rfl)
  have f := Nat.pow_right_injective hp (h (N+1) (by omega))
  rw [add_mul,one_mul,add_mul,one_mul] at f
  omega

end MRChecks.DualCounts
#print axioms MRChecks.DualCounts.equal
#print axioms MRChecks.DualCounts.corank
