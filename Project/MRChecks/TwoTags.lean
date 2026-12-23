import MRChecks.Tags

/-!
# Moving two entries in a single direction

Tags in different directions or in the auxiliary set are fixed.
Both entries are sent outside the original finite configuration.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.TwoTags
open MRChecks.Relabel MRChecks.Tags

variable {ι : Type} [DecidableEq ι] (U : Finset (Tag ι)) (x a : Vertex ι) (i : ι)

def fresh (j : ℕ) := U.sup Prod.snd + x i + a i + 1 + j

omit [DecidableEq ι] in
theorem avoids (j : ℕ) : (i,fresh U x a i j) ∉ U := by
  intro h
  have le : fresh U x a i j ≤ U.sup Prod.snd := Finset.le_sup (f := Prod.snd) h
  unfold fresh at le
  omega

theorem move_pair (hx : (i,x i) ∉ U) (ha : (i,a i) ∉ U) (different : x i ≠ a i)
    (j l : ℕ) (ne : j ≠ l) :
    ∃ σ, Directions σ ∧ Fixes σ U ∧
      (∀ t : Vertex ι, ∀ d, d ≠ i → move σ t d = t d) ∧
      move σ x = Function.update x i (fresh U x a i j) ∧
      move σ (Function.update x i (a i)) = Function.update x i (fresh U x a i l) := by
  let r := fresh U x a i j
  let s := fresh U x a i l
  have ra : (i,r) ≠ (i,a i) := by
    intro h
    have g := (Prod.mk.inj h).2
    unfold r fresh at g
    omega
  have rs : (i,r) ≠ (i,s) := by
    intro h
    have g := (Prod.mk.inj h).2
    unfold r s fresh at g
    omega
  have ax : (i,a i) ≠ (i,x i) := by simp [Ne.symm different]
  let τ : Perm ι := Equiv.swap (i,x i) (i,r)
  let σ : Perm ι := τ.trans (Equiv.swap (i,a i) (i,s))
  have ok : Permitted U σ :=
    .move τ (.move (Equiv.refl _) .id _ _ hx (avoids U x a i j) rfl)
      _ _ ha (avoids U x a i l) rfl
  obtain ⟨dir,hU⟩ := permitted ok
  have away (t : Vertex ι) (d : ι) (hd : d ≠ i) : move σ t d = t d := by
    have h (z : ℕ) : (d,t d) ≠ (i,z) := by simp [hd]
    simp only [move,σ,τ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (h _) (h _)]
  refine ⟨σ,dir,hU,away,?_,?_⟩
  · funext d
    by_cases hd : d = i
    · subst d
      simp only [move,σ,τ,Equiv.trans_apply,Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne ra rs,Function.update_self]
      rfl
    · rw [away _ _ hd,Function.update_of_ne hd]
  · funext d
    by_cases hd : d = i
    · subst d
      simp only [move,σ,τ,Equiv.trans_apply,Function.update_self,
        Equiv.swap_apply_of_ne_of_ne ax ra.symm,Equiv.swap_apply_left]
      rfl
    · rw [away _ _ hd,Function.update_of_ne hd,Function.update_of_ne hd]

end MRChecks.TwoTags
#print axioms MRChecks.TwoTags.move_pair
