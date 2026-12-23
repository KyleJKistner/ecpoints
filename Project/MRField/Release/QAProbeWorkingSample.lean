import MRField.Release.QAProbeNativeVertices
import MRField.Release.QAProbeWorkingWindows
import MRField.Release.QAProbeWorkingRule

/-! On a displayed sample the selected §5 realizations and §6
windows give a zero in the actual phase-test record. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8400
namespace QAProbe.Native
open MRField MRField.Sampling MRField.Phase MRField.Arrays QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions MRChecks.Tags MRChecks.Relabel
open Panel Record
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Γ Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)


open QAProbe.ReadingPlan
namespace Sheets
variable {S : Shape A m t W} (T : Sheets S) (F : r.Panel e.event) (E : ByOption F)
    (hn : 1 < p^(m+1)) (M : Fin l → Catalogue K)
    (q anchor : Vertex (Fin l)) (v : Options (decorated F hn M))

local notation "D" => T.design F E
local notation "cols" => Design.columns D hn M q anchor q v
local notation "hi" => ReadingPlan.upper F hn M q v
local notation "lo" => Design.lower D hn M q anchor v

local notation "w₀" => v S.z (anchor S.z)
local notation "w₁" => v S.z (q S.z)

theorem displayed_reference (extra : T.Extra F (cols 0) hi) :
    (D).refAt hn M q anchor v = (D).reading lo hi := by
  rw [(D).reference hn M q anchor q v,← T.extra F E (cols 0) hi extra]
  rw [show S.o = (D).o from rfl,(D).actual_lower hn M q anchor q v]

structure Sample where
  width : ℕ
  Y : F.Matrix width
  a₀ : Fin l → Fin width
  a₁ : Fin l → Fin width
  first : F.corner Y a₀ = lo
  last : F.corner Y a₁ = hi
  extra : T.Extra F (cols 0) hi
  n : ℕ
  B : T.Pair F E Y a₀ a₁ W.J n
  R : S.Form
  tests : B.Windows w₀ w₁ R

variable [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W]
  {T F E hn M q anchor v} (C₀ : T.Sample F E hn M q anchor v)

theorem Sample.eq (C₀ : T.Sample F E hn M q anchor v)
    (inc : (M S.z).Includes (D).singles) (nz : i ≠ 0) (odd : Odd p)
    (apart : F.prime ((lo) S.z) ≠ F.prime ((hi) S.z)) :
    (D).refAt hn M q anchor v (liftAt F hn M S.z w₁) =
      (D).refAt hn M q anchor v (liftAt F hn M S.z w₀) := by
  rw [T.displayed_reference F E hn M q anchor v C₀.extra]
  have first : F.unmark hn S.z (Catalogue.marks F (M S.z)) w₀ = F.corner C₀.Y C₀.a₀ S.z := by
    rw [C₀.first]
    exact (D).lower_z hn M q anchor v
  have last : F.unmark hn S.z (Catalogue.marks F (M S.z)) w₁ = F.corner C₀.Y C₀.a₁ S.z := by
    rw [C₀.last]
    rfl
  have sep : F.prime (F.corner C₀.Y C₀.a₀ S.z) ≠ F.prime (F.corner C₀.Y C₀.a₁ S.z) := by
    rwa [C₀.first,C₀.last]
  have e := C₀.B.compare w₀ w₁ C₀.tests inc nz odd first last sep
  rw [C₀.first,C₀.last] at e
  exact e

theorem Sample.zero (C₀ : T.Sample F E hn M q anchor v)
    (code : Question W ↪ ℕ) (marking : Marking (decorated F hn M) Γ Λ)
    (event : (∀ j, decorated F hn M j) → Prop)
    (stored : Stores code (T.ask F E hn M) marking)
    (inc : (M S.z).Includes (D).singles) (nz : i ≠ 0) (odd : Odd p)
    (apart : F.prime ((lo) S.z) ≠ F.prime ((hi) S.z)) :
    (marking.rules event).record v ∈ phase code (S.queries q anchor) 0 :=
  (T.phase_zero F E hn M code marking event stored q anchor v).mp (C₀.eq inc nz odd apart)

end Sheets
end QAProbe.Native
#print axioms QAProbe.Native.Sheets.displayed_reference
#print axioms QAProbe.Native.Sheets.Sample.eq
#print axioms QAProbe.Native.Sheets.Sample.zero
