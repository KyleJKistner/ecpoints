import MRChecks.ArrayData

/-!
# Constructing the abstract limit data from laws of the arrays

The first minimization records the cardinality of every positive face
support. The second scores are the sums of the two actual lattice grades.
The first minimization already fixes them, so the same stabilized event
is used for every permutation, scale and parity.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.FromArrays
open Set Filter MeasureTheory Topology MRChecks.Tags MRChecks.Predicate
open MRChecks.Patterns MRChecks.Relabel MRChecks.Conclusion MRChecks.Blocks
open MRChecks.ArrayLaw MRChecks.ArrayData MRChecks.Scored
open scoped MeasureTheory

variable {k colors M : ℕ} {Ω X : Type} [amb : MeasurableSpace Ω] [TopologicalSpace Ω]
    [BorelSpace Ω] [HasOuterApproxClosed Ω] [T2Space (ProbabilityMeasure Ω)]
    {ν : X → ProbabilityMeasure Ω} {f : Filter X} {θ : ProbabilityMeasure Ω}
    {S : Shape Ω k colors} {x : Vertex (Fin k)}
    {p : ℕ} [Fact p.Prime] {sch : Schedule k M colors} {cap : ℕ}

section law
variable [f.NeBot] {pres : Symmetric S ν f} {lim : Tendsto ν f (𝓝 θ)}
    (H : Arithmetic S pres lim x p sch cap) {i : S.Γ}

def count (r : ArrayData.Refinement (M := M) S pres lim x p cap i)
    (D : Finset (Fin k)) := (seen S.flag r D).ncard

omit [HasOuterApproxClosed Ω] [Fact (Nat.Prime p)] in
theorem frozen {r t : ArrayData.Refinement (M := M) S pres lim x p cap i}
    (h : t ≤ r) (e : count t = count r) : seen S.flag t = seen S.flag r := by
  funext D
  exact Set.eq_of_subset_of_ncard_le (monotone S.flag h D) (congrFun e D).ge

def full (H : Arithmetic S pres lim x p sch cap)
    (r : ArrayData.Refinement (M := M) S pres lim x p cap i) :
    Limit.Refinements (θ : Measure Ω) p sch (chain S.C x) (S.B x) cap where
  ι := Fin k
  C := S.C
  gen := S.gen
  R := ArrayData.Refinement (M := M) S pres lim x p cap i
  base := r
  event := fun t => t.event x
  pos := fun t => t.pos
  sub := by
    intro t
    filter_upwards [t.sub x] with z hz
    exact fun h => (hz h).1
  I := Finset (Fin k)
  J := Finset (Fin k)
  lattices := count
  dimensions := fun t d => score H.modules.left (seen S.flag t) d +
    score H.modules.right (seen S.flag t) d
  mono := fun _ _ h D => Set.ncard_le_ncard (monotone S.flag h D)
  nested := by
    intro a b h e
    rw [frozen h e]
  color := S.palette i
  left := fun t => score H.modules.left (seen S.flag t)
  right := fun t => score H.modules.right (seen S.flag t)
  lmono := fun t => Scored.growing _ _ (H.base _ t).1
  rmono := fun t => Scored.growing _ _ (H.base _ t).2
  bound := fun t D => (Nat.add_le_add (maximum _ _ D) (maximum _ _ D)).trans H.bound
  data := by
    intro t stable _ j hj w l r z a b triple
    have fixed : Fixed S.flag t := fun s hs => frozen hs (stable s hs)
    exact limits H t j hj w z a b triple fixed l r

include H in
theorem refine (pos : 0 < (θ : Measure Ω) (low θ p (chain S.C x) (S.B x) k M cap)) :
    Nonempty (Limit.Refinements (θ : Measure Ω) p sch (chain S.C x) (S.B x) cap) := by
  obtain ⟨i,h⟩ := available S pres lim x p M cap pos
  exact ⟨full H h.some⟩

end law

variable [T2Space Ω] [CompactSpace Ω]

theorem limit (S : Shape Ω k colors) (pres : Symmetric S ν f) (x : Vertex (Fin k))
    {a : ℝ} {R : X → Prop} (freq : ∃ᶠ y in f, R y) (ε : X → ℝ)
    (negligible : Tendsto ε f (𝓝 0))
    (keep : ∀ᶠ y in f, R y → a ≤ (ν y : Measure Ω).real (S.B x) + ε y)
    (data : ∀ (g : Filter X) [g.NeBot] (le : g ≤ f), (∀ᶠ y in g, R y) →
      ∀ (θ : ProbabilityMeasure Ω) (lim : Tendsto ν g (𝓝 θ)),
      Nonempty (Arithmetic S (fun σ h => (pres σ h).filter_mono le) lim x p sch cap)) :
    Limit.Realized p sch cap a := by
  apply Compact.realize (ν := ν) sch freq _ (S.closed x) ε negligible keep (chain S.C x)
    (fun w i _ => ArrayLaw.growing S x w i) (fun w i _ => ArrayLaw.top S x w i)
  intro g ne le event θ lim pos
  exact refine (data g le event θ lim).some pos

end MRChecks.FromArrays
#print axioms MRChecks.FromArrays.limit
