import MRField.Release.QAInterpHybrid
import MRField.Release.QAInterpOffTest
import MRField.Release.QAInterpPanelShrink

/-! The hybrid support and the local inertia hypotheses of §6 on
all actual prolongations of the sampled panel. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 8800
namespace QAInterp.Cut
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d q h₀ b₀ : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event}
  {j : Fin l} {ht : t ≤ m}
  {Y : F.Matrix M} {u v : Fin l → Fin M} {J' : Finset (Fin l)} {side : Bool}
variable (same : ∀ S ⊂ insert j J', F.color (F.corner Y (QAInterp.vertex u v S)) =
    F.color (F.corner Y (QAInterp.vertex u v ∅)))
local notation "D" => insert j J'
local notation "G₀" => matrixGrid F j ht Y
local notation "η" => atVertex G₀ u v side
local notation "W" => fun S => F.corner Y (vertex u v S)
local notation "sites" => faceSites F Y u v ∅ D
variable (o f : QACorner.Point)
    (ho : QACorner.Point.place k o = F.prime (Y j (u j)))
    (hf : QACorner.Point.place k f = F.prime (Y j (v j)))
    (good : ∀ w ∉ s.S, QACorner.Good.sound A p w.resPrime)
local notation "R" => kept F j Y u v J'
local notation "pl" => QACorner.Point.place k

include ho hf in
theorem covers : Mixed.Covers sites R o f := by
  intro w
  rw [ho,hf]
  constructor
  · intro hw
    by_cases hs : w ∈ R
    · exact .inl hs
    by_cases h₀ : w = F.prime (Y j (u j))
    · exact .inr (.inl h₀)
    exact .inr (.inr (Classical.byContradiction fun ne => off_sites hs h₀ ne hw))
  rintro (h|rfl|rfl)
  · exact kept_sub h
  · exact lower_mem j
  exact upper_mem j (mem_insert_self _ _)

theorem unramified_at (i : QACorner.Point) (off : pl i ∉ sites) :
    QACorner.UnramifiedAt j J' η i :=
  fun I hi => unused_action (F := F) (Y := Y) (u := u) (v := v)
    (j := j) (J' := J') (ht := ht) (side := side) i.2 off I hi

include ho hf good in
theorem unramified_outside (w : Site k) (hw : w ∉ R)
    (a : w ≠ pl o) (b : w ≠ pl f) :
    QACorner.Good.sound A p w.resPrime ∧
    QACorner.UnramifiedAt j J' η (QACorner.standard w) ∧
    ¬ QACorner.Kummer.Keep R o f (QACorner.standard w) := by
  have off := off_sites hw (fun h => a (h.trans ho.symm)) (fun h => b (h.trans hf.symm))
  refine ⟨good w (fun h => hw (.inl (.inl h))),unramified_at _ ?_,?_⟩
  · rwa [QACorner.Point.standard_place]
  exact mt (Mixed.keep sites R o f (covers o f ho hf)
    (i := QACorner.standard w) (.inr (.inr ⟨w,a,b,rfl⟩))).mp
      (by rwa [QACorner.Point.standard_place])

include ho hf in
theorem avoided (out : j ∉ J') : pl o ∉ R ∧ pl f ∉ R := by
  rw [ho,hf]
  exact ⟨kept_out out _,kept_out out _⟩

end QAInterp.Cut
#print axioms QAInterp.Cut.covers
#print axioms QAInterp.Cut.unramified_at
#print axioms QAInterp.Cut.unramified_outside
#print axioms QAInterp.Cut.avoided
