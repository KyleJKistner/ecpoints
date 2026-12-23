import MRField.Release.QAProbeWorkingPairs

/-! On the old grid the distinguished coordinate z is held at its
anchor. The differences involving z vanish identically. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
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

open MRChecks.Power MRChecks.Raw
variable {V U R : Type} [AddCommGroup V] [AddCommGroup U]
    [Module (Coeff.O p t) V] [Module (Coeff.O p t) U] [AddCommGroup R]

theorem Column.fixed_fit (D : Column F V U R) {u v : F.Vertex} {z : Fin l}
    (eq : v z = u z) (H : Finset (Fin l)) (hz : z ∈ H) : D.Fits u v H := by
  have base : face F u v {z} = u := by
    funext i
    by_cases e : i = z
    · subst i
      simp [face,eq]
    simp [face,e]
  have zero : D.raw u v H = 0 := by
    rw [← insert_erase hz,D.displacement u v (H.erase z) (notMem_erase _ _),base,sub_self]
  intro g
  exact ⟨0,by rw [zero,Pi.zero_apply,map_zero,smul_zero]⟩

namespace Sheets
variable {S : Shape A m t W} {T : Sheets S} {M : ℕ} {Y : F.Matrix M}
    {u v : Fin l → Fin M} {J' : Finset (Fin l)}

theorem fixed_integrable (eq : v S.z = u S.z)
    (all : ∀ H ⊆ J', T.Fits F (F.corner Y u) (F.corner Y v) H) :
    T.Integrable F Y u v J' := by
  intro H hH
  by_cases hz : S.z ∈ H
  · have h : F.corner Y v S.z = F.corner Y u S.z := congrArg (Y S.z) eq
    exact ⟨(T.X F).fixed_fit h H hz,(T.Y F).fixed_fit h H hz⟩
  refine all H (fun i hi => (mem_insert.mp (hH.1 hi)).resolve_left ?_)
  exact fun e => hz (e ▸ hi)

end Sheets
end QAProbe.Native
#print axioms QAProbe.Native.Column.fixed_fit
#print axioms QAProbe.Native.Sheets.fixed_integrable
