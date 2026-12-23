import MRField.Release.QAProbeWorkingDesign

/-! Integrality depends only on the alternative entries actually
used on the face. -/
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

theorem Column.Fits.agree {D : Column F V U R} {u v : F.Vertex} {I : Finset (Fin l)}
    (fit : D.Fits u v I) (w : F.Vertex) (same : ∀ i ∈ I, v i = w i) : D.Fits u w I := by
  have he : D.raw u v I = D.raw u w I := by
    unfold Column.raw diff
    apply sum_congr rfl
    intro S hs
    have e : face F u v S = face F u w S := by
      funext j
      by_cases h : j ∈ S
      · simp [face,h,same j (mem_powerset.mp hs h)]
      simp [face,h]
    simp only [empty_union,e]
  intro g
  rw [← he]
  exact fit g

theorem Sheets.Fits.agree {S : Shape A m t W} {T : Sheets S} {u v : F.Vertex} {I : Finset (Fin l)}
    (fit : T.Fits F u v I) (w : F.Vertex) (same : ∀ i ∈ I, v i = w i) : T.Fits F u w I :=
  ⟨fit.1.agree w same,fit.2.agree w same⟩

end QAProbe.Native
#print axioms QAProbe.Native.Column.Fits.agree
#print axioms QAProbe.Native.Sheets.Fits.agree
