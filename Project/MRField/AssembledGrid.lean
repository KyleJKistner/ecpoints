import MRField.Slices
import MRField.SingleLocal

/-!
# Actual characters on a conditioned product

All coordinates outside the chosen directions contribute a common
factor. The full local characters agree at those places and at every
place of the reserve.
-/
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

variable {l : ℕ}

namespace Axes
variable {e} (r : e.Axes l)

variable {v : r.Rest} {α : r.Outside → (Arch.number k)ˣ} {y : r.Readings}


def each {j : Fin l} (w : r.Cell α y j) := Auxiliary.factor s w.val.val

def anchor (v : r.Rest) :=
  e.ν * ∏ t : r.Outside, single s.s (v t).val

theorem assembled (v : r.Rest) (z : r.Product α y) :
    e.assembled (r.plug v z) = r.anchor v * ∏ j, r.each (z j) := by
  unfold Experiment.assembled
  rw [product_assemble,← r.index.prod_comp,Fintype.prod_sum_type]
  have h1 (j : Fin l) :
      single s.s (r.plug v z (r.index (.inl j))).val = r.each (z j) := by
    change single s.s (r.combine (v,fun u => (z u).val) (r.pos j)).val = _
    rw [selected]
    rfl
  have h2 (j : r.Outside) :
      single s.s (r.plug v z (r.index (.inr j))).val = single s.s (v j).val := by
    change single s.s (r.combine (v,fun u => (z u).val) (r.fixed j)).val = _
    rw [constant]
  simp_rw [h1,h2]
  rw [anchor,mul_assoc,mul_comm (∏ t : r.Outside, single s.s (v t).val)]

theorem quotient (v : r.Rest) (z z' : r.Product α y) :
    e.assembled (r.plug v z) / e.assembled (r.plug v z') =
      ∏ j, r.each (z j) / r.each (z' j) := by
  rw [assembled,assembled,prod_div_distrib,mul_div_mul_left_eq_div]

theorem reserved (hn : 1 < n) (v : r.Rest) (z : r.Product α y)
    (w : Place (Arch.number k)) (hw : w ∈ region s.S) :
    (e.assembled (r.plug v z)).component w = (r.anchor v).component w := by
  rw [assembled,Hecke.component_mul]
  apply mul_eq_left.mpr
  change Hecke.componentHom w _ = _
  rw [map_prod]
  exact prod_eq_one fun j _ => Auxiliary.reserved hn (zero_lt_one.trans_le e.scale.lower)
    (z j).val w hw

theorem same (hn : 1 < n) (ha : ∀ u, Pole s.S (r.old v u) (α u))
    (z z' : r.Product α y) (u : r.Outside) :
    (e.assembled (r.plug v z)).component (r.old v u).place =
      (e.assembled (r.plug v z')).component (r.old v u).place := by
  rw [assembled,assembled,Hecke.component_mul,Hecke.component_mul]
  congr 1
  change Hecke.componentHom (r.old v u).place _ = Hecke.componentHom (r.old v u).place _
  rw [map_prod,map_prod]
  refine prod_congr rfl fun j _ => ?_
  exact Auxiliary.equal_at hn (zero_lt_one.trans_le e.scale.lower) (r.retained v j) ha
    (z j).val (z' j).val ((z j).prop.trans (z' j).prop.symm) u

end Axes
end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.Axes.same
