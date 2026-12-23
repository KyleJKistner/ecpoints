import MRChecks.ReadStep
import MRChecks.FieldTest
import MRChecks.Coverage
import MRChecks.Surface

/-!
# A conditional-support step from scalar prime estimates

In a convergent family of array laws the old event can involve infinitely
many records. For each finite cylinder we require a fixed number of
doubled directions and the joint eligibility test on the resulting grid.
The bounds on scalar prime cells are those of FieldTest.Sample.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.TrialLimit
open Set Filter MeasureTheory Topology MRChecks.Relabel MRChecks.Tags
open MRChecks.Predicate MRChecks.ReadStep MRChecks.Approximation MRChecks.Patterns
open scoped MeasureTheory

variable {Ω ι X : Type} [amb : MeasurableSpace Ω] [TopologicalSpace Ω]
  [BorelSpace Ω] [HasOuterApproxClosed Ω]
  [DecidableEq ι] [Fintype ι] {U : Finset (Tag ι)} {x : Vertex ι} {D : Finset ι}
  {C : Tests ι Ω} {Base B : Family ι Ω} {L : Type} {O : Record ι Ω L}
  {θ : ProbabilityMeasure Ω} {A : Action C (θ : Measure Ω)}
  {ν : X → ProbabilityMeasure Ω} {f : Filter X}
  {r : Cut A x Base} {R : Frame U x D} {p : ℕ} [Fact p.Prime]

omit amb [BorelSpace Ω] [HasOuterApproxClosed Ω] [DecidableEq ι] [Fintype ι] in
theorem closed_piece (closed : ∀ I Y, Y ∈ C I → IsClopen Y)
    {D : Set ι} {Y : Set Ω} (h : Y ∈ groupPieces C x D) : IsClopen Y := by
  change Piece C x D Y at h
  induction h with
  | all => exact isClopen_univ
  | atom _ _ I _ E e => exact closed I E e
  | inter _ _ _ _ a b => exact a.inter b

structure Test (A : Action C (θ : Measure Ω)) (ν : X → ProbabilityMeasure Ω)
    (f : Filter X) (R : Frame U x D) (p : ℕ) [Fact p.Prime]
    (O : Record ι Ω L) (r : Cut A x Base) (F Y : Set Ω) where
  J : Type
  [fJ : Fintype J]
  swap : J → Perm ι
  ok : ∀ j, Directions (swap j)
  avoid : Finset (Tag ι)
  disj : Disjoint (keep R) avoid
  eligible : Set Ω
  clopen : IsClopen eligible
  grid : Coverage.Grid O r (⋂ j, A.act (swap j) ⁻¹' Patch.test r.event x R.a (old R)) eligible
  d : ℕ
  hd : 0 < d
  n : ℕ
  [positive : NeZero n]
  a : ℝ
  c : ℝ
  K : ℝ
  ha : 0 < a
  hc : 0 < c
  t : X → ℝ
  tt : Tendsto t f atTop
  supply : ∀ I Z, Disjoint I avoid → Z ∈ C I → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ s in f, Nonempty (FieldTest.Sample p d n K a c (t s)
      (corr (ν s : Measure Ω) Y F Z (1/(p:ℝ)))
      ((ν s : Measure Ω).real (miss (fun j => A.act (swap j)) eligible Z)) δ)

attribute [instance] Test.fJ Test.positive

structure Reading (A : Action C (θ : Measure Ω)) (ν : X → ProbabilityMeasure Ω)
    (f : Filter X) (R : Frame U x D) (p : ℕ) [Fact p.Prime]
    (O : Record ι Ω L) (r : Cut A x Base) (B : Family ι Ω) where
  F : Set Ω
  mask : ∃ I, (R.o,x R.o) ∉ I ∧ F ∈ C I
  surface : Surface.Samples R r ν f p O (B x) F
  test : ∀ Y ∈ groupPieces C x D, Nonempty (Test A ν f R p O r F Y)

variable [f.NeBot] (lim : Tendsto ν f (𝓝 θ))
    (gen : Generated (ambient := amb) C) (closed : ∀ I Y, Y ∈ C I → IsClopen Y)
    (cont : ∀ σ, Directions σ → Continuous (A.act σ))
    [Finite L] (frozen : Fixed O r) (frame : U = r.aux)

include lim gen closed cont frozen frame in
theorem attainable {F Y : Set Ω} (hF : IsClopen F) (hY : Y ∈ groupPieces C x D)
    (T : Test A ν f R p O r F Y) :
    Sampling.attainable p (∫ z in Y, Cylinder.centered F
      (Patch.test r.event x R.a (old R)) (1/(p:ℝ)) z ∂(θ : Measure Ω)) := by
  have reg : Regular A U r.event := frame.symm ▸ r.reg
  refine Approximation.trials Y F (fun j => A.act (T.swap j)) T.eligible lim T.hd
    (closed_piece closed hY) hF (Patch.meas reg _ _ _) gen (fixed R reg) T.disj closed
    (fun j => cont _ (T.ok j)) T.clopen (Coverage.implies frozen T.grid)
    (fun j _ h => (A.pres _ (T.ok j)).measure_preimage h.nullMeasurableSet) ?_
  intro I Z disj cz δ hd
  exact FieldTest.limit T.tt T.ha T.hc hd (T.supply I Z disj cz δ hd)

include lim gen closed cont frozen frame in
theorem assemble (read : Reading A ν f R p O r B) :
    Nonempty (Evidence C (θ : Measure Ω) r.event B R p) := by
  obtain ⟨I,_,m⟩ := read.mask
  have force := Surface.force R r frame lim (closed _ _ m) read.surface
  refine ⟨⟨read.F,read.mask,force,?_⟩⟩
  intro Y hY
  exact attainable lim gen closed cont frozen frame (closed _ _ m) hY (read.test Y hY).some

include lim gen closed cont frozen frame in
theorem step (b : Regular A ∅ B) (read : Reading A ν f R p O r B) :
    Nonempty (Records.Step (θ : Measure Ω) C p (B x) (r.event x)
      (info C x D) (info C x ↑(insert R.o D))) := by
  obtain ⟨d⟩ := assemble lim gen closed cont frozen frame read
  exact ⟨build R p gen (frame.symm ▸ r.reg) b d⟩

end MRChecks.TrialLimit
#print axioms MRChecks.TrialLimit.step
