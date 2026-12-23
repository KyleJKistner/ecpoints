import MRChecks.Interpolation

/-!
# Interpolation of the character action

For the action of one switch the multiplier is 1 + a_i t_i with
t_i^2 = π t_i. Take the product by processing a list of switches.
After reduction t_i^2 = 0. The distinguished-variable derivative has
an extra term involving a_z, with exactly the old action.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.Action

open Finset MRChecks.Interpolation

variable {ι R M N : Type} [DecidableEq ι] [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def adjust (π d : R) (i : ι) (X : Finset ι → M) (H : Finset ι) :=
  if i ∈ H then (1+π*d) • X H + d • X (H.erase i) else X H

def act (π : R) (a : ι → R) : List ι → (Finset ι → M) → Finset ι → M
  | [], X => X
  | i :: l, X => adjust π (a i) i (act π a l X)

def factor (π : R) (a : ι → R) (S : Finset ι) : List ι → R
  | [] => 1
  | i :: l => (if i ∈ S then 1+π*a i else 1) * factor π a S l

theorem on_face (π d : R) (i : ι) (X : Finset ι → M) (H : Finset ι) (hi : i ∉ H) :
    active π i (adjust π d i X) H = (1+π*d) • active π i X H := by
  simp only [active,adjust,hi,↓reduceIte,mem_insert_self,erase_insert hi]
  rw [smul_add,smul_add (1+π*d),smul_comm π (1+π*d),
    add_smul 1 (π*d) (X H),one_smul,mul_smul]
  abel

theorem eval_adjust (π d : R) (i : ι) (X : Finset ι → M) (S : Finset ι) :
    eval π (adjust π d i X) S = (if i ∈ S then 1+π*d else 1) • eval π X S := by
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    have e := notMem_erase i S
    conv_lhs => arg 3; rw [← insert_erase hi]
    conv_rhs => arg 2; arg 3; rw [← insert_erase hi]
    rw [face _ _ _ _ e,face _ _ _ _ e]
    unfold eval
    rw [smul_sum]
    apply sum_congr rfl
    intro H hH
    rw [on_face _ _ _ _ _ (notMem_mono (mem_powerset.mp hH) e),smul_comm]
  · rw [ite_eq_right hi,one_smul]
    exact Interpolation.congr π fun H hH => by simp [adjust,notMem_mono hH hi]

theorem eval_act (π : R) (a : ι → R) (l : List ι) (X : Finset ι → M) (S : Finset ι) :
    eval π (act π a l X) S = factor π a S l • eval π X S := by
  induction l with
  | nil => simp [act,factor]
  | cons i l ih => rw [act,factor,eval_adjust,ih,mul_smul]

theorem reduction (π : R) (a : ι → R) (l : List ι)
    (red : M →ₗ[R] N) (killed : ∀ n : N, π • n = 0)
    (X : Finset ι → M) (H : Finset ι) :
    red (act π a l X H) = act 0 a l (fun I => red (X I)) H := by
  induction l generalizing H with
  | nil => rfl
  | cons i l ih =>
    rw [act,act]
    by_cases h : i ∈ H <;>
      simp [adjust,h,add_smul,mul_smul,killed,ih]

def part (z : ι) (X : Finset ι → M) (H : Finset ι) := X (insert z H)

theorem part_act (π : R) (a : ι → R) (l : List ι) (X : Finset ι → M)
    (z : ι) (hz : z ∉ l) (H : Finset ι) :
    act π a l X (insert z H) = act π a l (part z X) H := by
  induction l generalizing H with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hne,hm⟩ := not_or.mp (mt List.mem_cons.mpr hz)
    simp only [act,adjust,mem_insert,Ne.symm hne,false_or,erase_insert_of_ne hne,ih hm]

theorem derivative (π : R) (a : ι → R) (l : List ι)
    (red : M →ₗ[R] N) (killed : ∀ n : N, π • n = 0)
    (X : Finset ι → M) (z : ι) (hz : z ∉ l) (H : Finset ι) (hn : z ∉ H) :
    red (act π a (z::l) X (insert z H)) =
      act 0 a l (part z (fun I => red (X I))) H +
      a z • act 0 a l (fun I => red (X I)) H := by
  rw [reduction π a _ red killed,act]
  simp only [adjust,mem_insert_self,↓reduceIte,zero_mul,add_zero,one_smul,
    erase_insert hn,part_act _ a l _ z hz]

end MRChecks.Action
#print axioms MRChecks.Action.derivative
#print axioms MRChecks.Action.eval_act
