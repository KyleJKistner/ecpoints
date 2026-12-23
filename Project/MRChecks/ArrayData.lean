import MRChecks.Single
import MRChecks.PairFlags
import MRChecks.ChosenTrial
import MRChecks.Selected

/-!
# The arithmetic assumptions on a convergent law of records

The bounded grade and the singleton records precede stabilization.
A reading on a stabilized event supplies the prime experiments and
observations for arbitrary strings ending in the normalized pair.
Detection and isolation are conclusions at the selected step.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.ArrayData
open Set Filter MeasureTheory Topology MRChecks.Tags MRChecks.Predicate
open MRChecks.Patterns MRChecks.Relabel MRChecks.Conclusion MRChecks.Blocks
open MRChecks.ArrayLaw MRChecks.ReadStep MRChecks.Twin MRChecks.Scored
open scoped MeasureTheory

variable {k colors M : ℕ}

abbrev initial (w : Order k) (j : ℕ) := Indexing.initial w j

theorem sets (w : Order k) (j : ℕ) : (initial w j : Set (Fin k)) = front w j := by
  ext
  simp [initial,Indexing.initial,front]

theorem add (w : Order k) {j : ℕ} {o : Fin k} (ho : (w o).val = j) :
    (↑(insert o (initial w j)) : Set (Fin k)) = front w (j+1) := by
  ext i
  rw [Finset.mem_coe,Finset.mem_insert,← Finset.mem_coe,sets]
  have h : i = o ↔ (w i).val = j := by rw [← ho,Fin.val_inj,w.injective.eq_iff]
  change i = o ∨ (w i).val < j ↔ (w i).val < j+1
  rw [h]
  omega

variable {Ω X : Type} [amb : MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
  [HasOuterApproxClosed Ω] [T2Space (ProbabilityMeasure Ω)]
  {ν : X → ProbabilityMeasure Ω} {f : Filter X} {θ : ProbabilityMeasure Ω}
  [f.NeBot] (S : Shape Ω k colors) (pres : Symmetric S ν f) (lim : Tendsto ν f (𝓝 θ))
  (x : Vertex (Fin k)) (p : ℕ) [Fact p.Prime] (sch : Schedule k M colors) (cap : ℕ)

abbrev Refinement (i : S.Γ) :=
  Cut (action S pres lim) x (lowColor S θ p M cap i)

structure Arithmetic where
  modules : Pairing p k colors S.L
  bound : colors * modules.left.grade.cap + colors * modules.right.grade.cap ≤ cap
  initialData : Single.Evidence S x modules ν f
  joint : PairFlags.Joint modules
  faces : ∀ i (r : Refinement (M := M) S pres lim x p cap i), Fixed S.flag r →
    ∀ j < M, ∀ w : Order k, ∀ z a b, Triple (S.palette i) w (sch.n j) z a b →
    ∀ W : Divided modules (seen S.flag r) (S.palette i z) (front w (sch.n j+2)),
    ∀ d ≤ 1,
    ∀ s : Directions.Split ((initial w (sch.n j+d)).erase z), Indexing.normal s a b →
      ∃ R : Frame r.aux x (initial w (sch.n j+d)),
        R.z = z ∧ (w R.o).val = sch.n j+d ∧
          Nonempty (ChosenTrial.Reading (action S pres lim) ν f R
            (Selected.plan (PairFlags.project joint W) s) S.flag r S.B)

variable {S pres lim x p sch cap}
  (H : Arithmetic S pres lim x p sch cap)
  {i : S.Γ} (r : Refinement (M := M) S pres lim x p cap i)

theorem Arithmetic.base (i : S.Γ) (r : Refinement (M := M) S pres lim x p cap i) :
    depth H.modules.left (seen S.flag r) ∧ depth H.modules.right (seen S.flag r) := by
  apply Single.both _ _ _ lim H.initialData r
  filter_upwards [r.sub x] with ω h
  exact fun hr => (h hr).1.1

include H in
theorem limits (j : ℕ) (hj : j < M) (w : Order k) (z a b : Fin k)
    (triple : Triple (S.palette i) w (sch.n j) z a b) (stable : Fixed S.flag r)
    (left : score H.modules.left (seen S.flag r) (Blocks.first w (sch.n j)) =
      score H.modules.left (seen S.flag r) (front w (sch.n j+2)))
    (right : score H.modules.right (seen S.flag r) (second w (sch.n j)) =
      score H.modules.right (seen S.flag r) (front w (sch.n j+2))) :
    ∃ U : Bipair.System p k,
      Bipair.generates U (Blocks.first w (sch.n j)) (second w (sch.n j)) ∧
      ∀ d ≤ 1, Bipair.detected U (Blocks.first w (sch.n j)) (second w (sch.n j)) d →
      Nonempty (Records.Step (θ : Measure Ω) S.C p (S.B x) (r.event x)
        (chain S.C x w (sch.n j+d)) (chain S.C x w (sch.n j+d+1))) := by
  obtain ⟨lp,rp⟩ := H.base i r
  obtain ⟨W⟩ := divide H.modules (seen S.flag r) (S.palette i z) (front w (sch.n j+2)) lp rp
  let G := PairFlags.project H.joint W
  have hg := H.faces i r stable j hj w z a b triple W
  obtain ⟨hl,hr⟩ := included w (sch.n j)
  refine ⟨common G (sch.n j),Twin.generates G lp rp _ hl hr left right,?_⟩
  intro d hd detect
  have fit := sch.fits j hj
  obtain ⟨q,hq,win⟩ := Selected.build G triple (by omega : sch.n j+d ≤ k) detect
  obtain ⟨R,_,ho,read⟩ := hg d hd q hq
  have step := ChosenTrial.step lim win S.gen S.clopen S.cont stable (frame := rfl)
    (regular S pres lim) read.some
  rwa [add w ho,sets] at step

end MRChecks.ArrayData
#print axioms MRChecks.ArrayData.limits
