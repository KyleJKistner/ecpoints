import MRField.Release.QACornerPanelSites
import MRField.Release.QAInterpPanelActive
import MRField.EnrichedMarks
import MRField.Release.QAInterpReadings

/-! A §6 arrangement at the actual inertia lifts used by the marked
panel. The points are those selected by the installed pointers. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8200
namespace QAProbe.Ledger
open MRField MRField.Sampling QAInterp MRField.ChangeLattice
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
open QACorner QACorner.Rows MRField.Orbit
variable {M n : ℕ} (ht : t ≤ m) (E : ByOption F) (Y : F.Matrix M)
    (u v : Fin l → Fin M) (z : Fin l) (J' : Finset (Fin l))

theorem trivial (ready : Ready A s n) : TrivialAt A (p^n) K := by
  intro g hg
  have h : Kummer.splitAt A p n ((Arch.group k).symm (Arch.group k g)) := ready.split hg
  rwa [MulEquiv.symm_apply_apply] at h

abbrev placeAt (j : Fin l) (a : Fin M) : QACorner.Point :=
  (E j (Y j a)).point (F.prime (Y j a))

abbrev elementAt (j : Fin l) (a : Fin M) : QACorner.Point.group k (placeAt F E Y j a) :=
  (E j (Y j a)).marked (F.prime (Y j a))

theorem marked_map (j : Fin l) (a : Fin M) :
    optionMark F E Y j a = QACorner.Point.map k (placeAt F E Y j a) (elementAt F E Y j a) :=
  ((E j (Y j a)).value (F.prime (Y j a))).symm

local notation "η" => atVertex (matrixGrid F z ht Y) u v false
local notation "S" => QACorner.Rows.retain F Y u v z J'
local notation "D" => insert z J'

theorem layout (ready : Ready A s n) (ok : NormalOptions F ht E)
    (d : QACorner.Rows.Distinct F Y u v z J')
    (colors : QACorner.Rows.Colors F Y u v z J') :
    QACorner.Arrangement A z J' η n S (placeAt F E Y z (u z)) (placeAt F E Y z (v z))
      (elementAt F E Y z (u z)) (elementAt F E Y z (v z)) := by
  have good : ∀ w ∉ s.S, QACorner.Good.sound A p w.resPrime := fun w h => (ready.good w h).1
  have mem : z ∈ D := mem_insert_self _ _
  refine QACorner.Rows.arrange ht ready d colors _ _ ?_ ?_ ?_ ?_
  · simpa only [QACorner.Rows.row,Experiment.Axes.Panel.corner,QAInterp.vertex,notMem_empty,ite_false] using
      (E z (Y z (u z))).place (F.prime (Y z (u z)))
  · simpa only [QACorner.Rows.row,Experiment.Axes.Panel.corner,QAInterp.vertex,ite_eq_left mem] using
      (E z (Y z (v z))).place (F.prime (Y z (v z)))
  · exact QAInterp.Cut.old_active (E z (Y z (u z))) d.apart good (trivial ready) z mem
      (d.change z mem) (ok z _)
  exact QAInterp.Cut.new_active (E z (Y z (v z))) d.apart good (trivial ready) z mem
    (d.change z mem) (ok z _)

variable (hn : 1 < p^(m+1)) (menu : Fin l → Menu K (p^(m+1)))
    (C₀ : Pointers F ht hn menu) (Z : Sampling.Uniform.Grid (Sample F hn menu) M)

theorem point_at (eq : ∀ j a, E j (ChangeLattice.plain F hn menu j (Z j a)) = (C₀ j (Z j a)).D)
    (j : Fin l) (a : Fin M) :
    placeAt F E (unmarkGrid F hn menu Z) j a = QACorner.point (C₀ j (Z j a)).selection.point :=
  (congrArg (fun D₁ : Marks k => D₁.point (F.prime (unmarkGrid F hn menu Z j a))) (eq j a)).trans
    (C₀ j (Z j a)).eq

end QAProbe.Ledger
#print axioms QAProbe.Ledger.trivial
#print axioms QAProbe.Ledger.marked_map
#print axioms QAProbe.Ledger.layout
#print axioms QAProbe.Ledger.point_at
