import MRField.Stabilized
import MRChecks.Single

/-! # A finite vertex with the chosen label and a retained singleton flag -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRField.Arrays.Sequence
open Set Filter MeasureTheory Topology MRChecks MRChecks.Relabel MRChecks.Tags
open MRChecks.Patterns MRChecks.ArrayLaw
open scoped Classical MeasureTheory
variable {k colors : ℕ} {ε : ℝ} {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    (T : Sequence k ε) (m : T.Program Γ Λ) (palette : Γ → Fin k → Fin colors)
    (x : Vertex (Fin k)) {g : Filter ℕ} [g.NeBot]
    {θ : ProbabilityMeasure (Records k Γ Λ)} (lim : Tendsto (T.law m) g (𝓝 θ))
local notation "S" => description (L := Λ) palette
local notation "μ" => (θ : Measure (Records k Γ Λ))

include lim in
theorem observed {A : Set (Records k Γ Λ)} (cl : IsClopen A) (pos : 0 < μ A) :
    ∀ᶠ d in g, ∃ z, ((m d).rules (T.event d)).record z ∈ A := by
  have hp : 0 < (μ).real A := ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)
  filter_upwards [(Compact.mass lim cl).eventually (lt_mem_nhds hp)] with d hd
  let r := (m d).rules (T.event d)
  change 0 < ((draw (T.X d)).map r.record).real A at hd
  rw [Measure.real,Measure.map_apply r.measurable cl.isOpen.measurableSet] at hd
  exact MeasureTheory.nonempty_of_measure_ne_zero (ENNReal.toReal_pos_iff.mp hd).1.ne'

include lim in
theorem witnessed {a : Action (S).C μ}
    {base : Predicate.Family (Fin k) (Records k Γ Λ)} (r : Cut a x base)
    (i : Γ) (selected : r.event x ≤ᵐ[μ] (S).code i x) :
    ∀ᶠ d in g, ∃ z : ∀ j, T.X d j, T.event d z ∧ (m d).paint z = i ∧
      (m d).value ∅ z (fun j => z j.val) ∈ seen (S).flag r ∅ := by
  let B := {ω | (S).flag ∅ x x ω ∈ seen (S).flag r ∅}
  have cl : IsClopen B := (coordinate (face ∅ x x) {v : Output Γ Λ | v.value ∈ seen (S).flag r ∅}).1
  have ok : Clean r.aux ∅ x x := ⟨r.off,by simp⟩
  have incl : r.event x ≤ᵐ[μ] (S).code i x ∩ B := by
    filter_upwards [selected,recorded (S).flag r ok] with ω h known
    exact fun hω => ⟨h hω,known (by simpa [Patch.empty] using hω)⟩
  have pos : 0 < μ ((S).code i x ∩ B) := r.pos.trans_le (measure_mono_ae incl)
  filter_upwards [T.observed m lim (((S).piece i x).inter cl) pos] with d hd
  obtain ⟨z,code,mem⟩ := hd
  let y := atPoint (T.X d) x z
  change (if T.event d y then some ((m d).paint y) else none) = some i at code
  by_cases ht : T.event d y
  · rw [ite_eq_left ht] at code
    exact ⟨y,ht,Option.some.inj code,mem⟩
  simp [ht] at code

end MRField.Arrays.Sequence
#print axioms MRField.Arrays.Sequence.witnessed
