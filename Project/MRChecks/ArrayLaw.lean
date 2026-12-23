import MRChecks.TrialLimit

/-!
# Exchangeability, positive color selection and increasing information

The structure describes a single alphabet of records, action, target and
colors. Invariance of the laws is required only in the finite experiments.
No low-count or positive-refinement information is provided as input.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.ArrayLaw
open Set Filter MeasureTheory Topology MRChecks.Tags MRChecks.Predicate
open MRChecks.Patterns MRChecks.Relabel MRChecks.Conclusion MRChecks.Blocks
open scoped MeasureTheory

structure Shape (Ω : Type) [amb : MeasurableSpace Ω] [TopologicalSpace Ω] (k colors : ℕ) where
  C : Tests (Fin k) Ω
  gen : Generated (ambient := amb) C
  clopen : ∀ I Y, Y ∈ C I → IsClopen Y
  act : Perm (Fin k) → Ω ≃ᵐ Ω
  cont : ∀ σ, Directions σ → Continuous (act σ)
  basic : ∀ σ, Directions σ → ∀ I E, E ∈ C I → act σ ⁻¹' E ∈ C (I.image σ)
  back : ∀ σ, Directions σ → ∀ I E, E ∈ C I → (act σ).symm ⁻¹' E ∈ C (I.image σ.symm)
  B : Family (Fin k) Ω
  closed : ∀ x, IsClopen (B x)
  target : ∀ σ, Directions σ → ∀ x, act σ ⁻¹' B x = B (move σ x)
  Γ : Type
  [finite : Fintype Γ]
  code : Γ → Family (Fin k) Ω
  piece : ∀ i x, IsClopen (code i x)
  color : ∀ σ, Directions σ → ∀ i x, act σ ⁻¹' code i x = code i (move σ x)
  cover : ∀ x, B x ⊆ ⋃ i, code i x
  palette : Γ → Fin k → Fin colors
  L : Type
  [fL : Finite L]
  flag : Record (Fin k) Ω L

attribute [instance] Shape.finite Shape.fL
variable {Ω X : Type} [amb : MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
    {k colors : ℕ} (S : Shape Ω k colors) (ν : X → ProbabilityMeasure Ω)
    (f : Filter X) {θ : ProbabilityMeasure Ω}

def Symmetric := ∀ σ, Directions σ → ∀ᶠ y in f, (ν y).map (S.act σ) = ν y

variable {ν f}
    (pres : Symmetric S ν f) (lim : Tendsto ν f (𝓝 θ)) [f.NeBot]
    [T2Space (ProbabilityMeasure Ω)]

def action (pres : Symmetric S ν f) (lim : Tendsto ν f (𝓝 θ)) :
    Action S.C (θ : Measure Ω) where
  act := S.act
  pres := by
    intro σ h
    refine ⟨(S.act σ).measurable,?_⟩
    apply Measure.ext
    intro Y hm
    rw [Measure.map_apply (S.act σ).measurable hm]
    exact Compact.symmetry lim (S.cont σ h) (pres σ h) Y hm
  basic := S.basic
  back := S.back

theorem regular : Regular (action S pres lim) ∅ S.B :=
  ⟨fun x => (S.closed x).isOpen.measurableSet,fun σ h _ x =>
    EventuallyEq.of_eq (S.target σ h x)⟩

theorem colored (i : S.Γ) : Regular (action S pres lim) ∅ (S.code i) :=
  ⟨fun x => (S.piece i x).isOpen.measurableSet,fun σ h _ x =>
    EventuallyEq.of_eq (S.color σ h i x)⟩

def lowColor (θ : ProbabilityMeasure Ω) (p M cap : ℕ) (i : S.Γ) : Family (Fin k) Ω :=
  fun x => low (θ : Measure Ω) p (chain S.C x) (S.B x) k M cap ∩ S.code i x

variable (x : Vertex (Fin k)) (p M cap : ℕ)

theorem available
    (pos : 0 < (θ : Measure Ω) (low θ p (chain S.C x) (S.B x) k M cap)) :
    ∃ i, Nonempty (Cut (action S pres lim) x (lowColor S θ p M cap i)) := by
  have some : ∃ i, 0 < (θ : Measure Ω) (lowColor S θ p M cap i x) := by
    by_contra! h
    have none := measure_iUnion_null (μ := (θ : Measure Ω))
      (fun i => nonpos_iff_eq_zero.mp (h i))
    refine pos.ne' (measure_mono_null ?_ none)
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp (S.cover x hy.1)
    exact mem_iUnion.mpr ⟨i,hy,hi⟩
  obtain ⟨i,hi⟩ := some
  have base := joint (low_event S.gen (regular S pres lim) p M cap) (colored S pres lim i)
  exact ⟨i,⟨Patterns.first base hi⟩⟩

omit [BorelSpace Ω] [T2Space (ProbabilityMeasure Ω)] in
theorem growing (w : Order k) (j : ℕ) :
    chain S.C x w j ≤ chain S.C x w (j+1) :=
  incl S.C x (fun _ h => Nat.lt_succ_of_lt h)

omit [BorelSpace Ω] [T2Space (ProbabilityMeasure Ω)] in
theorem top (w : Order k) (j : ℕ) : chain S.C x w j ≤ amb :=
  bounded S.C x _ S.gen

end MRChecks.ArrayLaw
#print axioms MRChecks.ArrayLaw.available
