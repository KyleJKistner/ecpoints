import MRChecks.Layout
import MRChecks.Coverage
import MRChecks.FiniteGrid

/-!
# The joint subspace recorded on the doubled grid

The old event uses finitely many face flags and a joint span on the
specific slots of a plan. Eligibility is defined by these observations.
No law on the prime being tested enters this event.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Observed
open Set Filter MeasureTheory Topology MRChecks.Relabel MRChecks.Tags MRChecks.Predicate
open MRChecks.Patterns MRChecks.Recenter MRChecks.Layout
open scoped MeasureTheory

variable {k p : ℕ} [Fact p.Prime] {Ω L X : Type} [amb : MeasurableSpace Ω]
    [TopologicalSpace Ω] {θ : ProbabilityMeasure Ω} {ν : X → ProbabilityMeasure Ω} {f : Filter X} {C : Tests (Fin k) Ω} {A : Action C (θ : Measure Ω)}
    {x : Vertex (Fin k)} {E : Family (Fin k) Ω} {O : Record (Fin k) Ω L}
    {r : Cut A x E} {Z : Set Ω} {P : Plan p k L}

local notation "μ" => (θ : Measure Ω)

structure Grid (ν : X → ProbabilityMeasure Ω) (f : Filter X)
    (O : Record (Fin k) Ω L) (r : Cut A x E) (Z : Set Ω) (P : Plan p k L) where
  flags : ∀ H y a l, IsClopen {ω | O H y a ω = l}
  tags : Slots k → Finset (Tag (Fin k))
  inj : Function.Injective tags
  Face : Type
  [fac : Fintype Face]
  dir : Face → Finset (Fin k)
  pt : Face → Vertex (Fin k)
  anchor : Face → Vertex (Fin k)
  clean : ∀ u, Clean r.aux (dir u) (pt u) (anchor u)
  onFace : ∀ u, Z ≤ᵐ[μ] Patch.all r.event (pt u) (anchor u) (dir u)
  I : Type
  [count : Fintype I]
  record : Ω → I
  finite : ∀ i, IsClopen {z | record z = i}
  joint : I → Observation P
  project : ∀ j, ∃ v a, Clean r.aux (support P j) v a ∧
    Z ≤ᵐ[μ] Patch.all r.event v a (support P j) ∧ ∀ i,
    FiniteGrid.OnSamples ν f {z | record z = i} (fun z =>
      ∀ y ∈ joint i, y j ∈ Submodule.span (ZMod p) (values P j (O (support P j) v a z)))
  diagrams : ∀ i, 0 < μ (Z ∩ {z | record z = i}) →
    ∀ j, (∀ l, values P j l = ∅) ∨
      Nonempty (FiniteGrid.Copies ν f O r tags (support P) (values P) (joint i) (Z ∩ {z | record z = i}) j)

attribute [instance] Grid.fac Grid.count

variable (g : Grid ν f O r Z P)

def faces := ⋂ u, {ω | O (g.dir u) (g.pt u) (g.anchor u) ω ∈ seen O r (g.dir u)}
def eligible := faces g ∩ {ω | Joint.isolates (U P (seen O r)) (g.joint (g.record ω))}

def observed : Set (Observation P) :=
  {K | ∃ ω ∈ eligible g, g.joint (g.record ω) = K}

theorem included {K : Observation P} (hK : K ∈ observed g) :
    Joint.isolates (U P (seen O r)) K := by
  obtain ⟨ω,hω,rfl⟩ := hK
  exact hω.2

theorem closed [Finite L] : IsClopen (eligible g) := by
  refine IsClopen.inter ?_ ?_
  · exact isClopen_iInter_of_finite fun u => Surface.clopen_flag _ (g.flags (g.dir u) (g.pt u) (g.anchor u)) _
  · exact Surface.clopen_flag _ g.finite {i | Joint.isolates (U P (seen O r)) (g.joint i)}

theorem accepted [Finite L] : Z ≤ᵐ[μ] faces g := by
  have all : ∀ᵐ ω ∂μ, ∀ u, ω ∈ Z →
      O (g.dir u) (g.pt u) (g.anchor u) ω ∈ seen O r (g.dir u) :=
    ae_all_iff.mpr fun u => (g.onFace u).trans (recorded O r (g.clean u))
  filter_upwards [all] with ω hω
  exact fun hz => mem_iInter.mpr fun u => hω u hz

variable [BorelSpace Ω] [HasOuterApproxClosed Ω] [f.NeBot] (lim : Tendsto ν f (𝓝 θ))

def coverage [Finite L] : Coverage.Grid O r Z (eligible g) where
  S := Slots k
  K := ZMod p
  V := Value P
  I := g.I
  tags := g.tags
  inj := g.inj
  H := support P
  values := values P
  record := g.record
  joint := g.joint
  project := by
    intro j
    obtain ⟨v,a,c,covered,h⟩ := g.project j
    refine ⟨v,a,c,covered,?_⟩
    let good := fun i => {l | ∀ y ∈ g.joint i, y j ∈ Submodule.span (ZMod p) (values P j l)}
    have inc : ∀ᵐ z ∂μ, ∀ i, g.record z = i → O (support P j) v a z ∈ good i := by
      apply ae_all_iff.mpr
      exact fun i => FiniteGrid.transfer lim (g.finite i)
        (Surface.clopen_flag _ (g.flags _ v a) (good i)) (h i)
    filter_upwards [inc] with z hz
    exact fun _ => hz _ rfl
  diagrams := by
    intro i hi j
    exact (g.diagrams i hi j).imp_right (fun h => ⟨FiniteGrid.diagram lim g.flags h.some⟩)
  rule := by
    intro i h
    filter_upwards [accepted g] with ω hω
    intro m
    have e : g.record ω = i := m.2
    exact ⟨hω m.1,show Joint.isolates (U P (seen O r)) (g.joint (g.record ω)) by
      rw [e]; exact h⟩

include lim in
theorem covered [Finite L] (stable : Fixed O r) : Z ≤ᵐ[μ] eligible g :=
  Coverage.implies stable (coverage g lim)

end MRChecks.Observed
#print axioms MRChecks.Observed.included
#print axioms MRChecks.Observed.covered
