import MRChecks.FromArrays

/-!
# Positive face supports suffice at each fixed clipping level

A compact space of finite records is used for each window. The error
accounts for restrictions made before drawing the prime options.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.WindowLaw
open Filter MeasureTheory Topology MRChecks.Tags MRChecks.ArrayLaw MRChecks.ArrayData
open MRChecks.Windows MRChecks.Blocks

variable {X : Type} {k M colors : ℕ}

structure Observations (f : Filter X) (p : ℕ) [Fact p.Prime]
    (s : Schedule k M colors) (cap : ℕ) (mass : X → ℝ) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  [top : TopologicalSpace Ω]
  [borel : BorelSpace Ω]
  [approx : HasOuterApproxClosed Ω]
  [compact : CompactSpace Ω]
  [sep : T2Space Ω]
  [lawSep : T2Space (ProbabilityMeasure Ω)]
  ν : X → ProbabilityMeasure Ω
  S : Shape Ω k colors
  symmetry : Symmetric S ν f
  x : Vertex (Fin k)
  ε : X → ℝ
  negligible : Tendsto ε f (𝓝 0)
  compare : ∀ᶠ y in f, mass y ≤ (ν y : Measure Ω).real (S.B x) + ε y
  data : ∀ (g : Filter X) [g.NeBot] (le : g ≤ f),
    ∀ (θ : ProbabilityMeasure Ω) (lim : Tendsto ν g (𝓝 θ)),
    Nonempty (Arithmetic S (fun σ h => (symmetry σ h).filter_mono le) lim x p s cap)

attribute [instance] Observations.meas Observations.top Observations.borel Observations.approx
  Observations.compact Observations.sep Observations.lawSep

variable {f : Filter X} {p d cap l : ℕ} [Fact p.Prime]

theorem realize {mass : X → ℝ} {s : Schedule k M colors}
    (o : Observations f p s cap mass) {a : ℝ} (freq : ∃ᶠ y in f, a ≤ mass y) :
    Limit.Realized p s cap a := by
  refine FromArrays.limit o.S o.symmetry o.x freq o.ε o.negligible ?_
    (fun g _ le _ θ h => o.data g le θ h)
  filter_upwards [o.compare] with y comp
  exact fun h => h.trans comp

def Series (f : Filter X) (p : ℕ) [Fact p.Prime] (u : X → Slice d)
    (colors cap l : ℕ) :=
  ∀ M b, Nonempty (Observations f p (schedule colors l M b) cap
    (fun y => kept (u y) b (upper colors l M b)))

theorem arrays {u : X → Slice d} (s : Series f p u colors cap l) :
    Density.Arrays f p u colors cap l :=
  fun M b _ _ h => realize (s M b).some h

theorem negligible {u : X → Slice d} (hp : 2 < p) (s : Series f p u colors cap l) :
    Tendsto (fun y => mass (u y)) f (𝓝 0) :=
  Density.negligible f p hp u (arrays s)

end MRChecks.WindowLaw
#print axioms MRChecks.WindowLaw.negligible
