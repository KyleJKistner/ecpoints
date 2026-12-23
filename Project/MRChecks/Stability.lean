import MRChecks.RankData
import MRChecks.WindowLaw
import MRChecks.Proper

/-!
# Density one from the local rank experiments and the array data

This is a conditional theorem for probability laws on a family of
point groups. Constructing its inputs from an abelian variety, the
twists and the conductor count is part of the mathematical argument.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Stability
open Filter MeasureTheory MRChecks.Points MRChecks.PointDensity
open scoped Topology

variable {X : Type} (f : Filter X) (p : ℕ) [Fact p.Prime]

structure Input (rank : X → ℝ) where
  T : Type
  [finite : Fintype T]
  pools : T → X → Conductor.Pool
  factor : ℝ
  nonneg : 0 ≤ factor
  count : ∀ᶠ x in f, rank x ≤ factor * ∑ t, Conductor.mass (pools t x)
  cutoff : T → ℕ → ℕ
  bounds : T → Quotas.Bounds
  types : T → Type
  [ft : ∀ t, Fintype (types t)]
  [dt : ∀ t, DecidableEq (types t)]
  [nt : ∀ t, Nonempty (types t)]
  exposure : ∀ t b, ∀ᶠ x in f, ∃ D : RankData.Distribution (bounds t) (types t) b,
    Conductor.loss (pools t x) (cutoff t b) ≤ 1/((b:ℝ)+1) + RankData.bill D
  records : ∀ t b, ∃ colors cap l,
    WindowLaw.Series f p (fun x => Conductor.clip (pools t x) (cutoff t b)) colors cap l

attribute [instance] Input.finite Input.ft Input.dt Input.nt

def reduce {r : X → ℝ} (h : Input f p r) : Conductor.Input f p r where
  T := h.T
  pools := h.pools
  factor := h.factor
  nonneg := h.nonneg
  count := h.count
  cutoff := h.cutoff
  constants := fun t => Quotas.constants (h.bounds t) (Fintype.card (h.types t))
  residual := by
    intro t b
    filter_upwards [h.exposure t b] with x hx
    obtain ⟨D,hD⟩ := hx
    obtain ⟨d,hd⟩ := RankData.combine D
    exact ⟨d,hD.trans (add_le_add le_rfl hd)⟩
  arrays := by
    intro t b
    obtain ⟨c,m,l,u⟩ := h.records t b
    exact ⟨c,m,l,WindowLaw.arrays u⟩

variable {P I : Type} [AddCommGroup P] [MeasurableSpace I]
    (μ : X → Measure I) [∀ x, IsProbabilityMeasure (μ x)]
    (q : Proper.Count f) (D : Family P I)

theorem stability (hp : 2 < p) (hit : Proper.FixedSubfields μ q D)
    (input : Input f p (rank D μ)) :
    Tendsto (fixed D μ) f (𝓝 1) :=
  Proper.stability μ q D hp hit (reduce f p input)

theorem local_data (hp : 2 < p) (hit : Proper.FixedSubfields μ q D)
    (input : Input f p (rank D μ)) (B : X → Set I) (me : MeasurableSet (equal D))
    {γ : ℝ} (pos : 0 < γ) (lower : ∀ᶠ x in f, γ ≤ (μ x).real (B x)) :
    Tendsto (fun x => (μ x).real (equal D ∩ B x) / (μ x).real (B x)) f (𝓝 1) :=
  Proper.local_data μ q D hp hit (reduce f p input) B me pos lower

end MRChecks.Stability
#print axioms MRChecks.Stability.stability
#print axioms MRChecks.Stability.local_data
