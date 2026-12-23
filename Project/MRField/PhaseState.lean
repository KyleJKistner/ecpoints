import MRField.EqualProduct
import MRField.BlockLaw
import MRChecks.Masked
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Using a common uniform alphabet for the two independent rows

Each position reads only component i of its own alphabet symbol.
Combining the two rows has exactly the uniform grid law.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField.Phase
open Finset Function MRChecks MRChecks.Box
open MRField.Sampling.Uniform MRField.Sites
open scoped BigOperators Classical
variable {I : Type} [DecidableEq I] [Fintype I]
  {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] {M : ℕ}

theorem equal_of_expect {A B : Type} [Fintype A] [Fintype B] [Nonempty A]
    [Nonempty B] {q : A → B}
    (he : ∀ f : B → ℝ, (𝔼 w, f (q w)) = 𝔼 y, f y) :
    EqualMass q ((Fintype.card A:ℝ)/Fintype.card B) := by
  refine ⟨by positivity,fun f => ?_⟩
  have h := he f
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    div_eq_iff (Nat.cast_pos.mpr Fintype.card_pos).ne'] at h
  rw [h]
  ring

abbrev Matrix (X : I → Type) (M : ℕ) := State (I × Fin M) (∀ i, X i)

def pairGrid (X : I → Type) (M : ℕ) :
    (∀ j : (I × Fin M) × Bool, X j.1.1) ≃ Grid X (M+M) where
  toFun z i := Fin.append (fun t => z ((i,t),false)) (fun t => z ((i,t),true))
  invFun w t := w t.1.1 (if t.2 then Fin.natAdd M t.1.2 else Fin.castAdd M t.1.2)
  left_inv := by
    intro z
    funext j
    obtain ⟨⟨i,t⟩,b⟩ := j
    cases b
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  right_inv w := by
    funext i
    exact Fin.append_castAdd_natAdd (m := M) (n := M) (f := w i)

def halves (w : Matrix X M) : Grid X (M+M) :=
  fun i => Fin.append (fun t => w ((i,t),false) i) (fun t => w ((i,t),true) i)

theorem distribution (P : Grid X (M+M) → Prop) :
    prob (fun w => P (halves w)) = prob P := by
  let h (j : (I × Fin M) × Bool) := equal_of_expect (q := fun w : ∀ i, X i => w j.1.1)
    (marginal (X := X) j.1.1)
  have he := EqualMass.pi (U := fun _ : (I × Fin M) × Bool => ∀ i, X i)
    (Y := fun j => X j.1.1) (p := fun j w => w j.1.1)
    (r := fun j => (Fintype.card (∀ i, X i):ℝ) / Fintype.card (X j.1.1)) h
  exact (he.equiv (pairGrid X M)).expect (fun v => if P v then 1 else 0)

def replace (i : I) (t : Fin M) (w : Matrix X M) (y : X i) : Matrix X M :=
  update w ((i,t),false) (update (w ((i,t),false)) i y)

theorem renew (i : I) (t : Fin M) (f : Matrix X M → ℝ) :
    (𝔼 w, f w) = 𝔼 w, 𝔼 y, f (replace i t w y) := by
  rw [resample ((i,t),false) f,resample ((i,t),false) (fun w => 𝔼 y, f (replace i t w y))]
  refine expect_congr rfl fun w _ => ?_
  simp only [replace,update_self,update_idem]
  exact resample (X := X) i (fun z => f (update w ((i,t),false) z))

end MRField.Phase
#print axioms MRField.Phase.renew
#print axioms MRField.Phase.distribution
