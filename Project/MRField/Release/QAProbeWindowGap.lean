import MRField.WindowUpper
import MRField.Release.QAProbeSampleMatrix
import MRField.Release.QACornerTrace
import MRField.Release.QAInterpPanel

/-! Pull the two signed gaps back to the actual two-mark matrix.
The corner supplied by the selected view is the top sampled vertex. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 8500
namespace QAProbe.Window
open MRField MRField.Sampling MRField.Sampling.Series MRField.Sampling.Series.Window
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Sites MRField.Euler MRField.Primes.Cells
open QAProbe MRField.Arrays QAInterp MRChecks.Tags
open MRChecks.Layout MRChecks.ReadStep MRChecks.Relabel MRChecks.Patterns Finset MeasureTheory
open scoped MeasureTheory

variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m t d l cap colors R : ℕ} [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {A : Type} {c : Atom (Arch.number k) (p^(m+1)) → A}
  {a b ε : ℝ} {B J : ℕ} {V : SAV.AbVar k}
  (W : Window s c (fun χ => atLayer V p t (m+1) χ ∧ Ambient.limited V p t (m+1) B R χ)
    (Change.obstacles V p t (m+1)) a b J ε p d colors l cap)
  (he : 0 < ε) (hn : 1 < p^(m+1)) (ht : t ≤ m)
  (M : ℕ → Fin W.count → Catalogue L) (d₀ : ℕ)
  {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
  (r : (W.series he hn (menus W.family M)).Program Γ Λ)
  (pal : Γ → Fin W.count → Fin colors)
  {q : Vertex (Fin W.count)} (draw : Options ((W.series he hn (menus W.family M)).X d₀))
  {I : Finset (Fin W.count)} {θ : ProbabilityMeasure (Records W.count Γ Λ)}
  {act : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records W.count Γ Λ))}
  {E : MRChecks.Predicate.Family (Fin W.count) (Records W.count Γ Λ)}
  {C₀ : Cut act q E} (fr : Frame C₀.aux q I) (z : Fin W.count)

local notation "menu" => menus W.family M
local notation "X" => W.series he hn menu
local notation "ω" => Marked.observe W.family (half_pos (half_pos he)) hn menu r d₀ draw
local notation "S" => description (L := Λ) pal
local notation "F" => W.atPanel d₀
local notation "Y" => SampleFace.matrix fr F hn (M d₀) draw
local notation "G" => matrixGrid F z ht Y
local notation "J₀" => insert z (I.erase z)
local notation "b₀" => SampleFace.first I
local notation "b₁" => SampleFace.last (l := W.count)
local notation "y" => Experiment.Axes.Panel.corner F Y (QAInterp.vertex b₀ b₁ J₀)

theorem sample_gaps (hz : z ∈ I) (hit : ω ∈ (S).B q) :
    ∀ side, MRChecks.Windows.free (Change.excluded V (atVertex G b₀ b₁ side J₀)
      (QACorner.Grid.lc G b₀ b₁ side J₀)) W.u W.top := by
  have e : QAInterp.vertex b₀ b₁ J₀ = b₁ := by
    rw [insert_erase hz]
    funext i
    by_cases hi : i ∈ I <;> simp [QAInterp.vertex,SampleFace.first,SampleFace.last,hi]
  have tip : y = W.forget he hn menu d₀ (atPoint ((X).X d₀) q draw) := by rw [e]; rfl
  have gap : MRChecks.Windows.free (Change.obstacles V p t (m+1) ((F).χ y)) W.u W.top := by
    rw [tip]
    exact (W.at_event he hn menu d₀ _ (W.target_at he hn menu d₀ r pal q draw hit)).2.2.2
  rw [Change.obstacles,dite_eq_left (layer_order F z ht y)] at gap
  intro side
  cases side
  · exact fun i hi => gap i (mem_union_left _ hi)
  exact fun i hi => gap i (mem_union_right _ hi)

end QAProbe.Window
#print axioms QAProbe.Window.sample_gaps
