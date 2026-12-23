import MRField.MarkedStep
import MRField.RecordTransfer
import MRChecks.FiniteGrid

/-! Collision estimates for the marked experiment. The balanced cover
preserves every finite subgrid probability even though the menu, its
order, and the number of prolongations can vary with the stage. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
namespace QAProbe.Marked
open MRField MRField.Sampling MRField.Arrays
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter MeasureTheory
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells
open scoped Topology MeasureTheory Classical

variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {n : ℕ} [NeZero n] {s : Setup h n} {A : Type} {c : Atom (Arch.number k) n → A}
  {a b ε : ℝ} {J l M : ℕ} {E : Character k → Prop}
  {T : Series s c E a b J ε} (D : T.Family l) (he : 0 < ε) (hn : 1 < n)
  (menu : ℕ → Fin l → Menu L n) {Γ Λ : Type}
  (r : (D.rich he hn menu).Program Γ Λ)
  {g : Filter ℕ} [g.NeBot] {θ : ProbabilityMeasure (Records l Γ Λ)}
  {f : Fin l → Fin M → ℕ} {R W : Set (Records l Γ Λ)}

abbrev Draws (d : ℕ) := Options ((D.rich he hn menu).X d)

def observe (d : ℕ) (v : Draws D he hn menu d) : Records l Γ Λ :=
  ((r d).rules ((D.rich he hn menu).event d)).record v

def apart (f : Fin l → Fin M → ℕ) (d : ℕ) (v : Draws D he hn menu d) : Prop :=
  D.apart he f d ((D.mark he hn menu).lower d v)

theorem collision (hf : ∀ j, Function.Injective (f j)) :
    Tendsto (fun d => (draw ((D.rich he hn menu).X d)).real
      {v | ¬ apart D he hn menu f d v}) atTop (𝓝 0) := by
  refine (D.collision he hn hf).congr (fun d => ?_)
  exact ((D.mark he hn menu).grid_prob d hf (fun z =>
    ¬ Uniform.separate (X := (D.sequence he).X d) (fun _ => (D.panels d).prime) z)).symm

theorem mass (d : ℕ) (hr : MeasurableSet R) :
    ((D.rich he hn menu).law r d : Measure (Records l Γ Λ)).real R =
    (draw ((D.rich he hn menu).X d)).real {v | observe D he hn menu r d v ∈ R} := by
  let t := (r d).rules ((D.rich he hn menu).event d)
  change ((draw ((D.rich he hn menu).X d)).map t.record).real R = _
  rw [Measure.real,Measure.map_apply t.measurable hr]
  rfl

omit [g.NeBot] in
theorem onSamples (le : g ≤ atTop) (hf : ∀ j, Function.Injective (f j))
    (hr : MeasurableSet R) (test : Records l Γ Λ → Prop)
    (meas : MeasurableSet {ω | test ω})
    (h : ∀ᶠ d in g, ∀ v, apart D he hn menu f d v →
      observe D he hn menu r d v ∈ R → test (observe D he hn menu r d v)) :
    MRChecks.FiniteGrid.OnSamples ((D.rich he hn menu).law r) g R test := by
  refine ⟨fun _ => R \ {ω | test ω},?_,?_⟩
  · apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
      ((collision D he hn menu hf).mono_left le)
    filter_upwards [h] with d hd
    rw [mass D he hn menu r d (hr.diff meas)]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    exact fun v hv ha => hv.2 (hd v ha hv.1)
  exact Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ hr h =>
    Classical.byContradiction fun n => h ⟨hr,n⟩

variable [Fintype Γ] [Fintype Λ] (le : g ≤ atTop)
    (lim : Tendsto ((D.rich he hn menu).law r) g (𝓝 θ))
    (hf : ∀ j, Function.Injective (f j))
include le lim hf

theorem transfer (hr : IsClopen R) (hw : IsClopen W)
    (h : ∀ᶠ d in g, ∀ v, apart D he hn menu f d v →
      observe D he hn menu r d v ∈ R → observe D he hn menu r d v ∈ W) :
    R ≤ᵐ[(θ : Measure (Records l Γ Λ))] W := by
  apply MRChecks.Compact.implication lim hr hw
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
    ((collision D he hn menu hf).mono_left le)
  filter_upwards [h] with d hd
  rw [mass D he hn menu r d (hr.isOpen.measurableSet.diff hw.isOpen.measurableSet)]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact fun v hv ha => hv.2 (hd v ha hv.1)

omit [g.NeBot] in
theorem realization (hr : IsClopen R) (hp : 0 < (θ : Measure (Records l Γ Λ)) R) :
    ∀ᶠ d in g, ∃ v, apart D he hn menu f d v ∧ observe D he hn menu r d v ∈ R := by
  have hpos : 0 < (θ : Measure (Records l Γ Λ)).real R :=
    ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  have hh := (collision D he hn menu hf).mono_left le
  filter_upwards [hh.eventually_lt (MRChecks.Compact.mass lim hr) hpos] with d hd
  rw [mass D he hn menu r d hr.isOpen.measurableSet] at hd
  by_contra! h
  apply hd.not_ge
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact fun v hv ha => h v ha hv

end QAProbe.Marked
#print axioms QAProbe.Marked.collision
#print axioms QAProbe.Marked.mass
#print axioms QAProbe.Marked.transfer
#print axioms QAProbe.Marked.realization
#print axioms QAProbe.Marked.onSamples
