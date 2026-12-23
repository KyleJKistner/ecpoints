import MRChecks.Stable
import MRChecks.ArrayLaw
import MRChecks.Twin

/-!
# Lower inclusion in the two lattices from one vertex

Each permitted singleton record on a sampled target vertex has a
crossed representative for every shift. The orbit hypothesis is
uniform, the representatives themselves may vary with the conductor.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Single
open Set Filter MeasureTheory Topology MRChecks.Power MRChecks.Scored
open MRChecks.ArrayLaw MRChecks.Twin MRChecks.Patterns MRChecks.Tags
open MRChecks.Relabel Submodule
open scoped MeasureTheory

variable {k colors l : ℕ} {L R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {π : R} (E : Side π l k colors L M) (v : L) (c : Fin colors)

structure Source where
  G : Type
  [g : Mul G]
  ρ : G → Module.End R M
  α : G → R
  units : ∀ g, IsUnit (α g)
  orbit : ∀ x ∉ multiples π 2 M,
    multiples π l M ≤ span R (Set.range fun g => ρ g x)
  f : G → M
  crossed : ∀ g h, f (g*h) = f g + α g • ρ g (f h)
  prim : ∃ g, f g ∉ multiples π 2 M
  seen : ∀ g, f g ∈ E.read c ∅ v

attribute [instance] Source.g

theorem one (t : Table k L) (h : v ∈ t ∅) (a : Source E v c) :
    multiples π l M ≤ lattice E t c ∅ := by
  let D : Unit → Finset (Fin k) := fun _ => ∅
  let F : Unit → a.G → Finset (Fin k) → M := fun _ g _ => a.f g
  have id : Stable.Identity π a.ρ D F (l+1) := by
    intro _ g u
    refine ⟨a.α g,fun _ => 0,a.units g,by simp,?_⟩
    intro H _
    simp [D,F,Action.act,a.crossed]
  obtain ⟨g,hg⟩ := a.prim
  apply (Stable.depth π a.ρ D F (l+1) id l a.orbit
    ⟨a.f g,⟨(),g,∅,Finset.empty_subset _,rfl⟩,hg⟩).trans
  apply sup_le_sup _ le_rfl
  refine span_mono ?_
  rintro _ ⟨_,u,_,_,rfl⟩
  exact ⟨∅,by simp,_,h,a.seen u⟩

variable {Ω X : Type} [amb : MeasurableSpace Ω] [TopologicalSpace Ω]
    [BorelSpace Ω] [HasOuterApproxClosed Ω]
    {ν : X → ProbabilityMeasure Ω} {f : Filter X} {θ : ProbabilityMeasure Ω}
    {p : ℕ} [Fact p.Prime] (S : Shape Ω k colors) (x : Vertex (Fin k))
    (D : Pairing p k colors S.L)

def good (u : S.L) := ∀ j, Nonempty (Source D.left u j) ∧ Nonempty (Source D.right u j)

structure Evidence (ν : X → ProbabilityMeasure Ω) (f : Filter X) where
  finite : ∀ v, IsClopen {ω | S.flag ∅ x x ω = v}
  supply : ∀ᶠ y in f, ∀ᵐ ω ∂(ν y : Measure Ω), ω ∈ S.B x → good S D (S.flag ∅ x x ω)

variable [f.NeBot] (lim : Tendsto ν f (𝓝 θ)) (h : Evidence S x D ν f)

include lim h in
theorem both {A : Action S.C (θ : Measure Ω)} {base : Predicate.Family (Fin k) Ω}
    (r : Cut A x base) (within : r.event x ≤ᵐ[(θ : Measure Ω)] S.B x) :
    depth D.left (seen S.flag r) ∧ depth D.right (seen S.flag r) := by
  let C := {ω | good S D (S.flag ∅ x x ω)}
  have cl : IsClopen C := Surface.clopen_flag _ h.finite {v | good S D v}
  have pass : S.B x ≤ᵐ[(θ : Measure Ω)] C := by
    apply Compact.implication lim (S.closed x) cl
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.supply] with y hy
    exact ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (ae_le_set.mp
      (show S.B x ≤ᵐ[(ν y : Measure Ω)] C from hy))).symm
  have clean : Clean r.aux ∅ x x := ⟨r.off,by simp⟩
  obtain ⟨ω,hω,known,ok⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    r.pos.ne' (ae_restrict_of_ae ((recorded S.flag r clean).and (within.trans pass)))
  have atv := known (by simpa [Patch.empty] using hω)
  have valid : good S D (S.flag ∅ x x ω) := ok hω
  exact ⟨fun j => one _ _ j _ atv (valid j).1.some,
    fun j => one _ _ j _ atv (valid j).2.some⟩

end MRChecks.Single
#print axioms MRChecks.Single.both
