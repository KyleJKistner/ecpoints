import MRField.Panel

/-!
# The primes and uniformizers at selected coordinates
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

namespace Panel
variable {r} {P : e.Vector → Prop} (F : r.Panel P) {u j : Fin l}


def prime (w : F.OptionAt j) : FinPlace (Arch.number k) := w.val.val.1

theorem outside (w : F.OptionAt j) : F.prime w ∉ s.S := w.val.prop.2

theorem raised (w : F.OptionAt j) : U < q (F.prime w) ∧ bin U i (q (F.prime w)) = r.which j :=
  have h := kind_at (zero_lt_one.trans_le e.scale.lower) w.val.prop.1
  ⟨h.1,h.2.1⟩

theorem distinct (w : F.OptionAt j) (v : F.OptionAt u) (hju : j ≠ u) :
    F.prime w ≠ F.prime v := by
  intro he
  apply hju
  apply r.order.injective
  rw [← (F.raised w).2,← (F.raised v).2,he]

theorem previous (w : F.OptionAt j) (v : r.Outside) :
    F.prime w ≠ r.old F.rest v :=
  Auxiliary.separated (zero_lt_one.trans_le e.scale.lower) (r.retained F.rest j) w.val v

def pole (w : F.OptionAt j) : (Arch.number k)ˣ :=
  (s.fixed.pole (F.outside w)).choose

theorem normalized (w : F.OptionAt j) : Pole s.S (F.prime w) (F.pole w) :=
  (s.fixed.pole (F.outside w)).choose_spec

theorem exponent (w : F.OptionAt j) : r.each w ^ n = 1 :=
  (s.s.ok _ (F.outside w) w.val.val.2).1.1

theorem unramified (w : F.OptionAt j) (v : F.OptionAt u) (hju : j ≠ u) :
    (r.each w).Unramified (F.prime v) :=
  Auxiliary.elsewhere w.val.val (F.outside w) (F.outside v) (F.distinct w v hju)

theorem detected (w : F.OptionAt j) (v : F.OptionAt u) (hju : j ≠ u)
    (x : (F.prime v).place.Completionˣ) :
    (r.each w).component (F.prime v).place x =
      label (F.prime v) (F.pole v) (r.each w) ^ (F.prime v).ord x := by
  have h := F.unramified w v hju
  rw [label_apply,h.component_eq,h.component_eq,(F.normalized v).normalized,zpow_one]

end Panel
end Axes
end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.Axes.Panel.detected
