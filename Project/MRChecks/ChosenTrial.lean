import MRChecks.Observed
import MRChecks.HistField
import MRChecks.TrialLimit

/-!
# One observation for the old grid and the fresh-prime experiment

Neither a signed-form hypothesis on the individual histories nor a
direct-sum hypothesis is needed. The arithmetic sampling data are for
an arbitrary pair of strings. Detection selects which to use.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.ChosenTrial
open Set Filter MeasureTheory Topology MRChecks.Relabel MRChecks.Tags MRChecks.Predicate
open MRChecks.Patterns MRChecks.ReadStep MRChecks.Approximation MRChecks.Layout
open scoped MeasureTheory

variable {p k : ℕ} [Fact p.Prime] {Ω L X : Type} [amb : MeasurableSpace Ω]
  [TopologicalSpace Ω] {U : Finset (Tag (Fin k))} {x : Vertex (Fin k)}
  {D : Finset (Fin k)} {C : Tests (Fin k) Ω} {Base B : Family (Fin k) Ω}
  {O : Record (Fin k) Ω L} {θ : ProbabilityMeasure Ω} {A : Action C (θ : Measure Ω)}
  {ν : X → ProbabilityMeasure Ω} {f : Filter X} {r : Cut A x Base} {R : Frame U x D}
  {P : Plan p k L} {F Y : Set Ω}

structure Test (A : Action C (θ : Measure Ω)) (ν : X → ProbabilityMeasure Ω)
    (f : Filter X) (R : Frame U x D) (P : Plan p k L)
    (O : Record (Fin k) Ω L) (r : Cut A x Base) (F Y : Set Ω) where
  J : Type
  [fJ : Fintype J]
  swap : J → Perm (Fin k)
  ok : ∀ j, Directions (swap j)
  avoid : Finset (Tag (Fin k))
  disj : Disjoint (keep R) avoid
  grid : Observed.Grid ν f O r (⋂ j, A.act (swap j) ⁻¹' Patch.test r.event x R.a (old R)) P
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
    ∀ᶠ s in f, Nonempty (HistField.Sample P (Observed.observed grid) d n K a c (t s)
      (corr (ν s : Measure Ω) Y F Z (1/(p:ℝ)))
      ((ν s : Measure Ω).real (miss (fun j => A.act (swap j)) (Observed.eligible grid) Z)) δ)

attribute [instance] Test.fJ Test.positive

structure Reading (A : Action C (θ : Measure Ω)) (ν : X → ProbabilityMeasure Ω)
    (f : Filter X) (R : Frame U x D) (P : Plan p k L)
    (O : Record (Fin k) Ω L) (r : Cut A x Base) (B : Family (Fin k) Ω) where
  F : Set Ω
  mask : ∃ I, (R.o,x R.o) ∉ I ∧ F ∈ C I
  surface : Surface.Samples R r ν f p O (B x) F
  test : ∀ Y ∈ groupPieces C x D, Nonempty (Test A ν f R P O r F Y)

variable [BorelSpace Ω] [HasOuterApproxClosed Ω] [f.NeBot]
    (lim : Tendsto ν f (𝓝 θ)) [Finite L] (det : wins P (seen O r))

def makeTest (S : Test A ν f R P O r F Y) : TrialLimit.Test A ν f R p O r F Y where
  J := S.J
  swap := S.swap
  ok := S.ok
  avoid := S.avoid
  disj := S.disj
  eligible := Observed.eligible S.grid
  clopen := Observed.closed S.grid
  grid := Observed.coverage S.grid lim
  d := S.d
  hd := S.hd
  n := S.n
  a := S.a
  c := S.c
  K := S.K
  ha := S.ha
  hc := S.hc
  t := S.t
  tt := S.tt
  supply := by
    intro I Z hi hz δ hd
    filter_upwards [S.supply I Z hi hz δ hd] with y hy
    exact ⟨HistField.certify det (fun _ => Observed.included S.grid) hy.some⟩

def makeReading (V : Reading A ν f R P O r B) : TrialLimit.Reading A ν f R p O r B where
  F := V.F
  mask := V.mask
  surface := V.surface
  test := fun Y h => ⟨makeTest lim det (V.test Y h).some⟩

variable
    (gen : Generated (ambient := amb) C) (closed : ∀ I Y, Y ∈ C I → IsClopen Y)
    (cont : ∀ σ, Directions σ → Continuous (A.act σ))
    (frozen : Fixed O r) (frame : U = r.aux)

include det lim gen closed cont frozen frame in
theorem step (b : Regular A ∅ B) (V : Reading A ν f R P O r B) :
    Nonempty (Records.Step (θ : Measure Ω) C p (B x) (r.event x)
      (info C x D) (info C x ↑(insert R.o D))) :=
  TrialLimit.step lim gen closed cont frozen frame b (makeReading lim det V)

end MRChecks.ChosenTrial
#print axioms MRChecks.ChosenTrial.step
