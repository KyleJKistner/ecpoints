import MRField.RealizeLabels
import MRField.CompleteRead

/-! # Exact local components and the conductor of every character in the experiment -/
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
variable (z : e.Vector)

abbrev word := (realize (kind s c) s.S U i e.ν e.ready.uniq z).val.2

theorem word_graph : Word.graph (e.word z) = Word.gather z :=
  realize_graph e.ready.uniq z

theorem word_out : Disjoint (e.word z).1 s.S := by
  apply Finset.disjoint_left.mpr
  intro v hv
  exact (realize (kind s c) s.S U i e.ν e.ready.uniq z).prop.2.2.2
    (Word.atSite (e.word z) ⟨v,hv⟩) (Word.attached _ _)

theorem distinct_sites : Function.Injective (e.site z) := by
  intro t u h
  have hi := Word.distinct (e.word z)
  rw [e.word_graph z] at hi
  have he := hi (Word.in_gather z t) (Word.in_gather z u) h
  exact Subtype.ext ((z t).prop.1.symm.trans
    ((congrArg (tag (kind s c) U i) he).trans (z u).prop.1))

theorem unit_read (t : e.T) :
    reading (e.site z t) (Arch.idele k (e.character z)) = (z t).val.2.val.val := by
  have ht (w : Atom (Arch.number k) n) (hw : w ∈ Word.graph (e.word z)) :
      reading w.1 (e.assembled z) = w.2.val.val := by
    obtain ⟨u,rfl⟩ := (Word.mem_graph _ _).mp hw
    exact s.s.read e.fixed (e.word_out z) u
  rw [character,MulEquiv.apply_symm_apply]
  exact ht _ ((e.word_graph z).symm ▸ Word.in_gather z t)

theorem place_read (v : FinPlace (Arch.number k)) :
    v ∈ Cond.ram (Arch.idele k (e.character z)) \ s.S ↔ ∃ t, e.site z t = v := by
  have hs : Cond.ram (e.assembled z) \ s.S = (e.word z).1 :=
    s.s.support e.fixed (e.word_out z)
  rw [character,MulEquiv.apply_symm_apply,hs,← Word.projected,e.word_graph]
  constructor
  · intro hv
    obtain ⟨a,ha,hv⟩ := mem_image.mp hv
    obtain ⟨t,rfl⟩ := (Word.mem_gather _ _).mp ha
    exact ⟨t,hv⟩
  rintro ⟨t,rfl⟩
  exact mem_image_of_mem _ (Word.in_gather z t)

theorem exponent : e.character z ^ n = 1 := by
  apply (Arch.idele k).injective
  rw [map_pow,character,MulEquiv.apply_symm_apply,map_one]
  exact s.s.assemble_pow e.fixed (e.word_out z)

theorem exact_order (hj : Sum.inr (j,none) ∈ e.T) : orderOf (e.character z) = n := by
  have ht := (kind_at (s := s) (c := c) (zero_lt_one.trans_le e.scale.lower)
    (w := (z (e.entry hj)).val) (j := j) (i := i) (z (e.entry hj)).prop.1).2.2.2
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (e.exponent z)) ?_
  have he := orderOf_map_dvd (reading (e.site z (e.entry hj))) (Arch.idele k (e.character z))
  rw [e.unit_read,Arch.order] at he
  exact (dvd_of_eq ht.symm).trans he

end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.unit_read
#print axioms MRField.Sampling.Experiment.place_read
#print axioms MRField.Sampling.Experiment.exact_order
