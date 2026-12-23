import MRField.Keys
import MRField.Space

/-!
# Bounding all realizations at once using the rounded cost
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Primes
open Finset Real Prime.PIT
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {n : ℕ} {S D : Finset (FinPlace K)}

open Euler Ray

namespace Cells
variable {U X : ℝ} {i j : ℕ}
variable {A : Type}

variable [NeZero n] (c : Atom K n → A) {T : Finset (Key K n A)}

def members (c : Atom K n → A) (S : Finset (FinPlace K)) (U : ℝ) (i : ℕ)
    (T : Finset (Key K n A)) :=
  {x : Packet n K | Word.Frame (tag c U i) (good S) T x}

theorem within (hu : 0 < U) (ht : Euler.val (value U i) T ≤ X)
    {x : Packet n K} (h : x ∈ members c S U i T) :
    x ∈ words q (Letter n) (domain S X) X := by
  have hc : Euler.val (charge U i) x.1 ≤ X := by
    rw [← weight c h.2.1,h.1]
    exact ht
  have hq : Euler.val q x.1 ≤ X :=
    (prod_le_prod₀ (fun _ _ => (zero_lt_one.trans (large _)).le)
      (fun v _ => (amount hu i v).1)).trans hc
  have hp : 0 ≤ X := ((val_pos (fun v => (large v).le) _).le.trans hq)
  refine mem_words.mpr (mem_window.mpr ⟨?_,hq⟩)
  intro v hv
  refine (mem_domain hp).mpr ⟨(val_mem (fun v => (large v).le) hv).trans hq,?_⟩
  exact h.2.2 _ (Word.attached x ⟨v,hv⟩)

theorem members_finite (hu : 0 < U) (ht : Euler.val (value U i) T ≤ X)
    (S : Finset (FinPlace K)) :
    (members c S U i T).Finite :=
  (Finset.finite_toSet _).subset (fun _ h => mem_coe.mpr (within c hu ht h))

theorem in_room (hu : 0 < U) (hu' : 1 ≤ width i * U) {x : Packet n K}
    (hx : x ∈ words q (Letter n) (domain S X) X)
    (hc : ¬ PairEvent (near (width i)) x.1)
    (hi : (1+width i)^x.1.card ≤ 2) :
    let T := Word.key (tag c U i) x
    simple T ∧ Euler.val (value U i) T ≤ 2*X ∧ x ∈ members c S U i T := by
  obtain ⟨hd,hq⟩ := mem_window.mp (mem_words.mp hx)
  obtain ⟨ha,hb⟩ := identifies c (x := x) (no_collision hu hu' _ hc)
  refine ⟨hb,(weight c ha).le.trans (rounded hu _ hi hq),rfl,ha,?_⟩
  exact fun a h => disjoint_left.mp (out S X) (hd (Word.supp x a h))

theorem unique_key {x : Packet n K} {T' : Finset (Key K n A)}
    (h : x ∈ members c S U i T) (h' : x ∈ members c S U i T') : T = T' :=
  h.1.symm.trans h'.1

theorem options (hu : 0 < U) (i j : ℕ) (u : A) (a : Atom K n) :
    tag c U i a = Sum.inr (j,u) ↔
      endpt U i j < q a.1 ∧ q a.1 ≤ endpt U i (j+1) ∧ c a = u := by
  rw [tag]
  split
  · rename_i h
    rw [Sum.inr.injEq,Prod.mk.injEq,← and_assoc,← bin_iff hu]
    simp [h]
  · rename_i h
    rw [← and_assoc,← bin_iff hu]
    simp [h]

end Cells
end Primes
end MRField
#print axioms MRField.Primes.Cells.in_room
