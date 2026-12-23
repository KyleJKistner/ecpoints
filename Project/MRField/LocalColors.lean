import MRField.PanelPlace

/-!
# Finite local colors of the actual vertex characters

On vertices with equal color the full local character at an active
prime depends only on its own option. At an old or reserved place no
color is needed.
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


abbrev Color (n l : ℕ) := Fin l → GroupOf (Fin l) n

def color (z : F.Vertex) (j : Fin l) :=
  (offsets (fun u => F.prime (z u)) (fun u => F.pole (z u))
    (F.exponent (z j))).choose

theorem color_value (z : F.Vertex) (j u : Fin l) :
    values (F.color z j) u = label (F.prime (z u)) (F.pole (z u)) (r.each (z j)) :=
  congrFun (offsets (fun u => F.prime (z u)) (fun u => F.pole (z u))
    (F.exponent (z j))).choose_spec u

theorem component {z z' : F.Vertex} (hu : z u = z' u) (hc : F.color z = F.color z')
    (j : Fin l) : (r.each (z j)).component (F.prime (z u)).place =
      (r.each (z' j)).component (F.prime (z u)).place := by
  by_cases he : j = u
  · rw [he,hu]
  have hh := F.color_value z' j u
  rw [← hu] at hh
  apply CFT.Char.ext
  intro x
  rw [F.detected _ _ he,F.detected _ _ he,← F.color_value z j u,← hh,hc]

theorem local_color {z z' : F.Vertex} (hu : z u = z' u) (hc : F.color z = F.color z') :
    (Arch.idele k (F.χ z)).component (F.prime (z u)).place =
    (Arch.idele k (F.χ z')).component (F.prime (z u)).place := by
  simp only [χ,character,MulEquiv.apply_symm_apply,put,r.assembled,Hecke.component_mul]
  congr 1
  change Hecke.componentHom (F.prime (z u)).place _ = Hecke.componentHom (F.prime (z u)).place _
  rw [map_prod,map_prod]
  exact prod_congr rfl fun j _ => F.component hu hc j

theorem colors : Nat.card (Color n l) = (n^l)^l := by
  rw [Nat.card_fun,Symbols.size,Nat.card_fin,Fintype.card_fin]

end Panel
end Axes
end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.Axes.Panel.local_color
