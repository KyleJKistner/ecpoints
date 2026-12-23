import MRField.Release.QAProbeSlotEvent

/-! A host observed grid using the marked step event, with the
physical tags, old flags, and decoded report on the actual mask. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace QAProbe.Slot
open MRField.Arrays MRField.Phase QAProbe.Record
open MRChecks.Layout MRChecks.Relabel MRChecks.Tags MRChecks.ReadStep
open MRChecks.Predicate MRChecks.Patterns MRChecks.FiniteGrid
open Finset Filter MeasureTheory
open scoped Classical MeasureTheory Topology
variable {p l : ℕ} [Fact p.Prime] {Γ Λ : Type} {W : Plan p l Λ}
    {q u : Vertex (Fin l)} {I : Finset (Fin l)}
    {θ : ProbabilityMeasure (Records l Γ Λ)}
    {A : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ Λ))}
    {E : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}
    {R : Cut A q E} (fr : Frame R.aux q I)
    {ν : ℕ → ProbabilityMeasure (Records l Γ Λ)} {g : Filter ℕ}
    (code : Question W ↪ ℕ)

def read (u : Vertex (Fin l)) : Records l Γ Λ → Report W :=
  report code (oldTags W.J fr.z fr.o q fr.a u)

def Projects (u : Vertex (Fin l)) (ν : ℕ → ProbabilityMeasure (Records l Γ Λ))
    (g : Filter ℕ) :=
  ∀ j, ∀ Z : Observation W,
    OnSamples ν g {ω | read fr code u ω = some Z} (fun ω =>
      ∀ y ∈ Z, y j ∈ Submodule.span (ZMod p)
        (values W j (flags l Γ Λ (support W j) (start W fr) (choose q u j) ω)))

theorem all_samples {X : Type} [MeasurableSpace X] {μ : ℕ → ProbabilityMeasure X}
    {a : Filter ℕ} {U : Set X} {ok : X → Prop} (yes : ∀ z, ok z) :
    OnSamples μ a U ok := by
  refine ⟨fun _ => ∅,?_,Eventually.of_forall fun i => Eventually.of_forall fun z _ _ => yes z⟩
  simpa only [measureReal_empty] using (tendsto_const_nhds (x := (0:ℝ)) (f := a))

variable {fr code}

theorem Projects.all (hp : Projects fr code u ν g) (j : Slots l) (i : Report W) :
    OnSamples ν g {ω | read fr code u ω = i} (fun ω =>
      ∀ y ∈ joint i, y j ∈ Submodule.span (ZMod p)
        (values W j (flags l Γ Λ (support W j) (start W fr) (choose q u j) ω))) := by
  cases i with
  | none =>
    apply all_samples
    intro ω y hy
    have ey : y = 0 := (Submodule.mem_bot (R := ZMod p) (M := MRChecks.Layout.Vector W)).mp hy
    rw [ey]
    exact Submodule.zero_mem _
  | some Z => exact hp j Z

variable (fr code)
def Present (u : Vertex (Fin l)) : Prop :=
  ∀ᵐ ω ∂(θ : Measure (Records l Γ Λ)), ω ∈ event fr u → read fr code u ω ≠ none

def Diagrams (u : Vertex (Fin l)) (ν : ℕ → ProbabilityMeasure (Records l Γ Λ))
    (g : Filter ℕ) : Prop :=
  ∀ Z : Observation W,
    0 < (θ : Measure (Records l Γ Λ)) (event fr u ∩ {ω | read fr code u ω = some Z}) →
      ∀ j, active W j →
        Nonempty (Copies ν g (flags l Γ Λ) R (tags q u) (support W) (values W) Z
          (event fr u ∩ {ω | read fr code u ω = some Z}) j)

variable (eq : W.J = I.erase fr.z)
    (act : ∀ σ, Directions σ → ∀ x, A.act σ x = readAfter σ x)
    (hu : Disjoint (keep fr) (MRChecks.Predicate.tags u))
    (ne : ∀ i, q i ≠ u i)
    (present : Present fr code u)
    (project : Projects fr code u ν g)
    (copies : Diagrams fr code u ν g)
    [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W]

omit [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W] in
theorem no_empty (hp : Present fr code u) :
    (θ : Measure (Records l Γ Λ)) (event fr u ∩ {ω | read fr code u ω = none}) = 0 := by
  have h0 : ∀ᵐ ω ∂(θ : Measure (Records l Γ Λ)), ω ∉
      event fr u ∩ {ω | read fr code u ω = none} := by
    filter_upwards [hp] with ω h
    exact fun he => h he.1 he.2
  rw [ae_iff] at h0
  simpa only [not_not,Set.ofPred_mem_eq] using h0

def grid : MRChecks.Observed.Grid ν g (flags l Γ Λ) R (event fr u) W where
  flags := flags_clopen
  tags := tags q u
  inj := injective q u ne
  Face := Slots l
  dir := support W
  pt _ := start W fr
  anchor j := choose q u j
  clean j := clean W fr j hu
  onFace j := covered W fr eq act hu j
  I := Report W
  count := reportType W
  record := read fr code u
  finite := report_clopen code _
  joint := joint
  project j := ⟨_,_,clean W fr j hu,covered W fr eq act hu j,project.all j⟩
  diagrams i hi j := by
    by_cases h : active W j
    · cases i with
      | none => exact (hi.ne (no_empty fr code present).symm).elim
      | some Z => exact .inr (copies Z hi j h)
    exact .inl (fun x => by rw [values,ite_eq_right h])

theorem fits : Fits code (oldTags W.J fr.z fr.o q fr.a u)
    (grid fr code eq act hu ne present project copies) :=
  ⟨names W fr u,fun _ => rfl⟩

end QAProbe.Slot
#print axioms QAProbe.Slot.Projects.all
#print axioms QAProbe.Slot.no_empty
#print axioms QAProbe.Slot.grid
#print axioms QAProbe.Slot.fits
