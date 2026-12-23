import MRField.Axes
import MRField.Unreserved
import MRField.ScoreTags

/-! # Losing one split slot changes the available supply by at most one -/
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
local notation "R" => e.Retained t

def mainSlot (u : R) : Bool := decide (fresh Auxiliary.split u.val.val)
def staticSlot (u : R) : Prop := frozen u.val.val

theorem static_size (D : Finset R) (hf : ∀ u ∈ D, e.staticSlot t u) :
    (D.card : ℝ) ≤ a*((i/J:ℕ):ℝ) := by
  have h : D.card ≤ (e.T.filter frozen).card := by
    refine card_le_card_of_injOn (fun u : R => u.val.val) ?_ ?_
    · exact fun u hu => mem_filter.mpr ⟨u.val.prop,hf u hu⟩
    exact fun _ _ _ _ h => Subtype.ext (Subtype.ext h)
  exact (Nat.cast_le.mpr h).trans e.ready.fixed

theorem retained_size : (Fintype.card R : ℝ) ≤ a*i :=
  e.length (e.others t)

theorem retained_supply :
    b/2*i ≤ (∑ u : R, Uniform.credit (e.mainSlot t u)) + 1 := by
  let D := univ.filter (fun u : R => fresh Auxiliary.split u.val.val)
  let f (u : R) := u.val.val
  have hs : e.T.filter (fresh Auxiliary.split) ⊆ insert t.val (D.image f) := by
    intro y hy
    obtain ⟨hT,hf⟩ := mem_filter.mp hy
    by_cases h : y = t.val
    · exact mem_insert.mpr (.inl h)
    let u : R := ⟨⟨y,hT⟩,fun he => h (congrArg Subtype.val he)⟩
    exact mem_insert_of_mem (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hf⟩,rfl⟩)
  have h : (e.T.filter (fresh Auxiliary.split)).card ≤ D.card + 1 :=
    (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))
  have he : (∑ u : R, Uniform.credit (e.mainSlot t u)) = (D.card : ℝ) := by
    simp only [Uniform.credit,mainSlot,decide_eq_true_eq,Finset.sum_boole,D]
  rw [he]
  exact e.ready.supply.trans (by exact_mod_cast h)

theorem retained_lower :
    b/2*i ≤ (Fintype.card R : ℝ) + 1 := by
  apply (e.retained_supply t).trans
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ ∑ _u : R, (1:ℝ) := sum_le_sum fun u _ => by unfold Uniform.credit; split <;> norm_num
    _ = _ := by simp

end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.static_size
#print axioms MRField.Sampling.Experiment.retained_supply
