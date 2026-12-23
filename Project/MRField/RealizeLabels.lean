import MRField.Representative

/-! # Every substituted label tuple occurs for a change of the reserved option -/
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

theorem attain (hn : 1 < n) (z : e.Vector) (hj : Sum.inr (j,none) ∈ e.T)
    (d : I ↪ e.T) (ho : ∀ v, d v ≠ e.entry hj)
    {α : I → (Arch.number k)ˣ} (hα : ∀ v, Pole s.S (e.places z d v) (α v))
    (y : GroupOf I n) :
    ∃ w : New s c U i j, labels (e.places z d) α
      (Arch.idele k (e.character (e.vary z hj w))) = values y := by
  let _ : Fintype (New s c U i j) := @Fintype.ofFinite _ (e.availability hj).2
  have hl := Auxiliary.law (c := c) hn e.scale (e.other z hj d ho) (e.length d) hα
  obtain ⟨t,ht⟩ := offsets (e.places z d) α (except_pow s.s e.fixed z (e.entry hj))
  obtain ⟨w,hw⟩ := hl.surjective (t/y)
  have hm : e.assembled (e.vary z hj w) =
      except s.s e.ν z (e.entry hj) * s.s.lift w.val.1 w.val.2 := by
    unfold assembled vary
    convert product_update s.s (ν := e.ν) e.ready.uniq z (e.entry hj) w using 1
    · congr 4
      exact Subsingleton.elim ..
    · rfl
  refine ⟨w,?_⟩
  rw [character,MulEquiv.apply_symm_apply,hm,translate hn (zero_lt_one.trans_le e.scale.lower)
    (e.other z hj d ho) hα w ht,hw,div_div_cancel]

end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.attain
