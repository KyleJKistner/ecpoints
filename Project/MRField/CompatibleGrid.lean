import MRField.Rectangle

/-!
# Local character agreements on the vertex set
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

variable {M : ℕ} {Γ : Type} {τ : ℝ}

namespace Rectangle
variable {F} {f : F.Vertex → Γ} (B : F.Rectangle M f)


def row (w : Fin l → Fin M) := F.corner B.data w
def char (w : Fin l → Fin M) : Character k := F.χ (B.row w)
def site (j : Fin l) (t : Fin M) := F.prime (B.data j t)

theorem injection : Function.Injective (fun z : Fin l × Fin M => B.site z.1 z.2) := by
  rintro ⟨i,v⟩ ⟨j,w⟩ he
  have h : i = j := by
    by_contra h
    exact F.distinct (B.data i v) (B.data j w) h he
  subst j
  exact Prod.ext rfl (B.apart i he)

theorem common (w w' : Fin l → Fin M) :
    F.color (B.row w) = F.color (B.row w') ∧ f (B.row w) = f (B.row w') :=
  Prod.mk.inj (B.constant w w')

theorem same (w w' : Fin l → Fin M) (hj : w j = w' j) :
    (Arch.idele k (B.char w)).component (B.site j (w j)).place =
    (Arch.idele k (B.char w')).component (B.site j (w j)).place :=
  F.local_color (u := j) (congrArg (B.data j) hj) (B.common w w').1

theorem fixed (hn : 1 < n) (w w' : Fin l → Fin M) (u : r.Outside) :
    (Arch.idele k (B.char w)).component (r.old F.rest u).place =
    (Arch.idele k (B.char w')).component (r.old F.rest u).place :=
  F.frozen hn (B.row w) (B.row w') u

theorem reserve (hn : 1 < n) (w w' : Fin l → Fin M)
    (v : Place (Arch.number k)) (hv : v ∈ region s.S) :
    (Arch.idele k (B.char w)).component v = (Arch.idele k (B.char w')).component v :=
  F.on_reserve hn (B.row w) (B.row w') v hv

theorem change (w w' : Fin l → Fin M) :
    Arch.idele k (B.char w / B.char w') =
    ∏ j, r.each (B.data j (w j)) / r.each (B.data j (w' j)) := by
  simp only [map_div,char,χ,character,MulEquiv.apply_symm_apply,put]
  exact r.quotient _ _ _

theorem hit {F : r.Panel e.event} {f : F.Vertex → Γ} (B : F.Rectangle M f)
    (w : Fin l → Fin M) : B.char w ∈ marks k n x ∧ E (B.char w) :=
  (F.favorable_iff (B.row w)).mp (B.full w)

end Rectangle
end Panel
end Axes
end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.Axes.Panel.Rectangle.change
