import MRField.ReserveProduct
import MRField.TrialSite

/-! # A product of retained prime options and their independent uniformizer labels -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m n : ℕ} [hp : Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {E : Character k → Prop}

namespace Experiment
open Symbols Finset
open scoped BigOperators
variable (e : Experiment s c E x U a b i J ε) {I : Type} [Fintype I]
variable (t : e.T)

abbrev Away := ∀ v : e.Retained t, e.Slot v.val
abbrev Decorated (u : e.Retained t) := e.Slot u.val × Circle n

def extend (z : e.Away t) (w : e.Slot t) : e.Vector :=
  Uniform.restore e.Slot t (z,w)

theorem extend_away (z : e.Away t) (w : e.Slot t) (u : e.Retained t) :
    e.extend t z w u.val = z u := Uniform.restored t z w u

private theorem swap_restore {D : Type} [DecidableEq D] (Y : D → Type) (d : D)
    (z : ∀ j : {j // j ≠ d}, Y j.val) (b w : Y d) :
    Function.update (Uniform.restore Y d (z,b)) d w = Uniform.restore Y d (z,w) := by
  funext v
  by_cases hv : v = d
  · subst v
    rw [Function.update_self]
    exact (congrArg Prod.fst ((Equiv.piSplitAt d Y).apply_symm_apply (w,z))).symm
  rw [Function.update_of_ne hv]
  exact (Uniform.restored d z b ⟨v,hv⟩).trans (Uniform.restored d z w ⟨v,hv⟩).symm

theorem change_reserve {j : ℕ} (hj : Sum.inr (j,none) ∈ e.T)
    (z : e.Away (e.entry hj)) (w b : New s c U i j) :
    e.vary (e.extend (e.entry hj) z b) hj w = e.extend (e.entry hj) z w := by
  exact swap_restore e.Slot (e.entry hj) z b w

def letters (z : e.Away t) (ψ : Character k) (v : e.Retained t) : qbar :=
  label (z v).val.1 (e.poleFor v.val (z v)) (Arch.idele k ψ)

theorem to_letters (z : e.Away t) (w : e.Slot t) (ψ : Character k) :
    e.readings t (e.extend t z w) ψ = e.letters t z ψ := by
  funext v
  change label (e.extend t z w v.val).val.1 (e.poleFor v.val (e.extend t z w v.val))
    (Arch.idele k ψ) = _
  rw [e.extend_away t z w v]
  rfl

variable (hj : Sum.inr (j,none) ∈ e.T) (hn : 1 < n)

include hn in
theorem every_letter (z : e.Away (e.entry hj))
    (y : GroupOf (e.Retained (e.entry hj)) n) :
    ∃ w : e.Slot (e.entry hj),
      e.letters (e.entry hj) z (e.character (e.extend (e.entry hj) z w)) = values y := by
  let t := e.entry hj
  let b := Classical.choice (e.options t).1
  let x := e.extend t z b
  have h := e.attain hn x hj (e.others t) (fun v => v.prop)
    (α := e.polesFor t x) (fun _ => e.is_pole _ _) y
  obtain ⟨w,hw⟩ := h
  refine ⟨w,?_⟩
  rw [← e.to_letters t z b,← e.change_reserve hj z w b]
  exact hw

include hn in
theorem label_product
    (Q : e.Away (e.entry hj) → (e.Retained (e.entry hj) → qbar) → Prop)
    {P : e.Vector → Prop} {η : ℝ} (he : 0 ≤ η) (hd : Uniform.Dense η P)
    (cover : ∀ z w, P (e.extend (e.entry hj) z w) → Q z
      (e.letters (e.entry hj) z (e.character (e.extend (e.entry hj) z w)))) :
    Uniform.Dense (η - 8*width i) (fun x : ∀ u, e.Decorated (e.entry hj) u =>
      Q (fun u => (x u).1) (values (fun u => (x u).2))) := by
  let ft (t : e.T) : Fintype (e.Slot t) := @Fintype.ofFinite _ (e.options t).2
  let _ (t : e.T) : Nonempty (e.Slot t) := (e.options t).1
  let t := e.entry hj
  let _ : Fintype (New s c U i j) := ft (e.entry hj)
  let read := fun z w => e.letters t z (e.character (e.extend t z w))
  have law : ∀ z, ∀ f : (e.Retained t → qbar) → ℝ, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      |(𝔼 w, f (read z w)) - 𝔼 y : GroupOf (e.Retained t) n, f (values y)| ≤ 8*width i := by
    intro z f hf
    let b := Classical.choice (e.options t).1
    have h := e.replace hn (e.extend t z b) hj (e.others t) (fun v => v.prop)
      (α := e.polesFor t (e.extend t z b)) (fun _ => e.is_pole _ _) f hf
    have he (w : New s c U i j) :
        e.readings t (e.extend t z b) (e.character (e.vary (e.extend t z b) hj w)) =
          read z w := by dsimp only [t]; rw [e.change_reserve hj z w b,e.to_letters]
    unfold readings at he
    simp only [he] at h
    convert h using 1
    congr 6 <;> exact Subsingleton.elim ..
  have hh := Uniform.replace_rank (Uniform.restore e.Slot t) read
    (values (I := e.Retained t) (n := n)) P Q law he hd cover
  let _ (u : e.Retained t) : Fintype (e.Slot u.val) := ft u.val
  let _ (u : e.Retained t) : Fintype (e.Decorated t u) :=
    inferInstanceAs (Fintype (e.Slot u.val × Circle n))
  let _ : Fintype ((∀ j : {j // j ≠ t}, e.Slot j.val) × GroupOf (e.Retained t) n) :=
    Fintype.ofFinite ((e.Away t) × GroupOf (e.Retained t) n)
  exact hh.transport (Uniform.pairProduct (fun u : e.Retained t => e.Slot u.val) (Circle n))

end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.every_letter
#print axioms MRField.Sampling.Experiment.label_product
