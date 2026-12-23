import MRField.Release.QAProbeColumn
import MRChecks.Replacement

/-! Integrality survives simultaneous changes of anchor. A guarded
report on the original copies thus supplies divisibility on the moved
face without imposing it as a separate condition on the new sample. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
namespace QAProbe.Native
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

open Panel
local notation "G₀" => GK (Arch.number k)


open MRChecks.Differences MRChecks.Replacement MRChecks.Raw
variable {V U R : Type} [AddCommGroup V] [AddCommGroup U]
    [Module (Coeff.O p t) V] [Module (Coeff.O p t) U] [AddCommGroup R]
    (D : Column F V U R) {τ : Type} [DecidableEq τ] (J₀ : List τ)
    (H : Finset (Fin l)) (N : (τ → Option Bool) → F.Vertex)

local notation "π" => Coeff.pi p t
local notation "base₀" => fun _ : τ => (none : Option Bool)

theorem Column.reanchor (simple : J₀.Nodup)
    (ordered : ∀ (a x : τ → Option Bool) (f : F.Vertex → V),
      delta a J₀ (f ∘ N) x = diff (fun S => f (face F (N a) (N x) S)) ∅ H)
    (a b : τ → Bool) (fit : ∀ z ∈ corners a b J₀, D.Fits (N base₀) (N (lift z)) H) :
    D.Fits (N (lift a)) (N (lift b)) H := by
  intro g
  let h : U →+ V := (π^(#H+D.h) • D.inc).toAddMonoidHom
  let f := fun v => D.val v g
  let v := fun z => if hz : z ∈ corners a b J₀ then (fit z hz g).choose else 0
  have identity (x y : τ → Option Bool) :
      delta x J₀ (f ∘ N) y = D.raw (N x) (N y) H g := by
    rw [ordered]
    simp only [Column.raw,diff,f,Finset.sum_apply,Pi.smul_apply]
  have eq : ∀ z ∈ corners a b J₀, (h ∘ v) z =
      (delta base₀ J₀ (f ∘ N) ∘ lift) z := by
    intro z hz
    rw [Function.comp_apply,Function.comp_apply,identity]
    dsimp only [v]
    rw [dite_eq_left hz]
    exact (fit z hz g).choose_spec.symm
  refine ⟨delta a J₀ v b,?_⟩
  change _ = h (delta a J₀ v b)
  rw [through,delta_on_corners a b J₀ _ _ eq,natural,MRChecks.Differences.reanchor _ _ J₀ simple,
    identity]

end QAProbe.Native
#print axioms QAProbe.Native.Column.reanchor
