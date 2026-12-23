import MRField.PhaseCube

/-!
# Locality of replacements and permutations of the copied options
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

open Arrays MRChecks.Tags MRChecks.Relabel
variable {x u : Vertex I} {S : Finset (Tag I)}

def turns (x u : Vertex I) (H : Finset I) : Perm I :=
  Equiv.prodCongrRight (fun i => if i ∈ H then Equiv.swap (x i) (u i) else Equiv.refl _)

omit [Fintype I] in
theorem directed (x u : Vertex I) (H : Finset I) : Directions (turns x u H) :=
  fun _ => rfl

namespace Mesh
variable (D : Mesh x u M) {i : I}

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem spare_same (hi : inside M S) (off : Disjoint S (Predicate.tags u))
    (w : Matrix X M) (i : I) (y : ∀ i, X i) :
    Coincide S (D.decode (update w (D.pos i,true) y)) (D.decode w) := by
  intro j n hn
  have h : n ≠ u j := fun g => Finset.disjoint_left.mp off hn
    ((Predicate.member _ _ _).mpr g)
  rw [D.first _ _ _ (hi _ hn) h,D.first _ _ _ (hi _ hn) h,update_of_ne (by simp)]

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem skips (hi : inside M S) (off : (i,x i) ∉ S) (w : Matrix X M) (y : ∀ i, X i) :
    Coincide S (D.decode (update w (D.pos i,false) y)) (D.decode w) := by
  intro j n hn
  by_cases h : n = u j
  · subst n
    rw [D.second,D.second,update_of_ne (by simp)]
  have ht : ((j,⟨n,hi _ hn⟩),false) ≠ (D.pos i,false) := by
    intro e
    have hv := Prod.mk.inj (Prod.mk.inj e).1
    have he : (j,n) = (i,x i) := Prod.ext hv.1 (congrArg Fin.val hv.2)
    exact off (he ▸ hn)
  rw [D.first _ _ _ (hi _ hn) h,D.first _ _ _ (hi _ hn) h,update_of_ne ht]

omit [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] in
theorem copied (hi : inside M S) (off : Disjoint S (Predicate.tags u))
    (w : Matrix X M) (H : Finset I) :
    Coincide S (D.decode (D.duplicate w H)) (permute X (turns x u H) (D.decode w)) := by
  intro i n hn
  have h : n ≠ u i := fun g => Finset.disjoint_left.mp off hn
    ((Predicate.member _ _ _).mpr g)
  rw [D.first _ _ _ (hi _ hn) h]
  change _ = D.decode w i ((if i ∈ H then Equiv.swap (x i) (u i) else Equiv.refl ℕ) n)
  by_cases h₁ : i ∈ H
  · rw [ite_eq_left h₁]
    by_cases h₂ : n = x i
    · subst n
      rw [Equiv.swap_apply_left,D.second]
      simp [duplicate,h₁,slot]
    have he : (⟨n,hi _ hn⟩ : Fin M) ≠ D.slot i := fun e => h₂ (congrArg Fin.val e)
    rw [Equiv.swap_apply_of_ne_of_ne h₂ h,D.first _ _ _ (hi _ hn) h]
    simp [duplicate,he]
  rw [ite_eq_right h₁,Equiv.refl_apply,D.first _ _ _ (hi _ hn) h]
  simp [duplicate,h₁]

end Mesh
end MRField.Phase
#print axioms MRField.Phase.Mesh.copied
