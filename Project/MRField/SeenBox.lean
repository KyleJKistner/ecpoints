import MRField.PositiveFlags
import MRField.BlockLaw

/-! # Every positive flag occurs on one finite box with all its lower records -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace MRField.Arrays.Sequence
open Set Filter MeasureTheory Topology MRChecks MRChecks.Relabel MRChecks.Tags
open MRChecks.Patterns MRChecks.ArrayLaw
open scoped Classical MeasureTheory
variable {k colors : ℕ} {ε : ℝ} {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    (T : Sequence k ε) (m : T.Program Γ Λ) (palette : Γ → Fin k → Fin colors)
    (x : Vertex (Fin k)) {g : Filter ℕ} [g.NeBot]
    {θ : ProbabilityMeasure (Records k Γ Λ)} (lim : Tendsto (T.law m) g (𝓝 θ))
local notation "S" => description (L := Λ) palette
local notation "μ" => (θ : Measure (Records k Γ Λ))


open MRField.Sampling

def binary (H : Finset (Fin k)) (y u : Vertex (Fin k)) (j : Fin k) (b : Fin 2) : ℕ :=
  if b = 0 then y j else if j ∈ H then u j else y j + 1

theorem binary_inj {H : Finset (Fin k)} {y u : Vertex (Fin k)} {U : Finset (Tag (Fin k))}
    (h : Clean U H y u) (j : Fin k) : Function.Injective (binary H y u j) := by
  have ne : binary H y u j 0 ≠ binary H y u j 1 := by
    by_cases hj : j ∈ H
    · simpa [binary,hj] using (h.2 j hj).2
    simp [binary,hj]
  intro i i' h'
  fin_cases i <;> fin_cases i' <;> first | rfl | exact (ne h').elim | exact (ne h'.symm).elim

def node {X : Fin k → Type} (z : Uniform.Grid X 2) (I : Finset (Fin k)) (j : Fin k) :=
  z j (if j ∈ I then 1 else 0)

def faceValue {X : Fin k → Type} (q : Marking X Γ Λ) (z : Uniform.Grid X 2)
    (I : Finset (Fin k)) := q.value I (node z ∅) (fun j => z j.val 1)

theorem node_grid {X : Fin k → Type} (z : Options X)
    (y u : Vertex (Fin k)) {I H : Finset (Fin k)} (sub : I ⊆ H) :
    node (subgrid X (binary H y u) z) I = atPoint X (Patch.corner y u I) z := by
  funext j
  by_cases hj : j ∈ I
  · simp [node,subgrid,binary,atPoint,Patch.corner,hj,sub hj]
  simp [node,subgrid,binary,atPoint,Patch.corner,hj]

theorem value_grid {X : Fin k → Type} (q : Marking X Γ Λ) (z : Options X)
    (y u : Vertex (Fin k)) {I H : Finset (Fin k)} (sub : I ⊆ H) :
    faceValue q (subgrid X (binary H y u) z) I =
      q.value I (atPoint X y z) (fun j => z j.val (u j.val)) := by
  unfold faceValue
  rw [node_grid z y u (Finset.empty_subset H),Patch.none]
  congr 1
  funext j
  simp [subgrid,binary,sub j.property]

structure Complete (table : Finset (Fin k) → Set Λ) (i : Γ) (H : Finset (Fin k))
    (v : Λ) (d : ℕ) (z : Uniform.Grid (T.X d) 2) : Prop where
  top : faceValue (m d) z H = v
  keep : ∀ I ⊆ H, T.event d (node z I)
  label : ∀ I ⊆ H, (m d).paint (node z I) = i
  lower : ∀ I ⊆ H, faceValue (m d) z I ∈ table I

omit [g.NeBot] in
include lim in
theorem realize_seen {a : Action (S).C μ} {base : Predicate.Family (Fin k) (Records k Γ Λ)}
    (r : Cut a x base) (i : Γ) (selected : ∀ w, r.event w ≤ᵐ[μ] (S).code i w)
    (ok : ∀ d, Uniform.Grid (T.X d) 2 → Prop)
    (avoid : ∀ f : Fin k → Fin 2 → ℕ, (∀ j, Function.Injective (f j)) →
      Tendsto (fun d => (draw (T.X d)).real {z | ¬ ok d (subgrid (T.X d) f z)}) g (𝓝 0))
    {H : Finset (Fin k)} {v : Λ} (hv : v ∈ seen (S).flag r H) :
    ∀ᶠ d in g, ∃ z, ok d z ∧ T.Complete m (seen (S).flag r) i H v d z := by
  obtain ⟨y,u,clean,pos⟩ := conditions_pos palette x r i H v selected hv
  let f := binary H y u
  filter_upwards [T.observed_avoiding m lim (conditions_closed palette x r i H v y u)
    pos _ (avoid f (binary_inj clean))] with d hd
  obtain ⟨z,good,hv',lo⟩ := hd
  have words (I : Finset (Fin k)) (hi : I ⊆ H) :
      T.event d (node (subgrid (T.X d) f z) I) ∧
      (m d).paint (node (subgrid (T.X d) f z) I) = i := by
    have h := (mem_iInter.mp lo (⟨I,Finset.mem_powerset.mpr hi⟩ : H.powerset)).1
    let w := atPoint (T.X d) (Patch.corner y u I) z
    change (if T.event d w then some ((m d).paint w) else none) = some i at h
    rw [node_grid z y u hi]
    split at h
    · exact ⟨by assumption,Option.some.inj h⟩
    contradiction
  refine ⟨_,good,?_,fun I h => (words I h).1,fun I h => (words I h).2,?_⟩
  · rw [value_grid _ z y u (Finset.Subset.refl H)]
    exact hv'
  intro I hi
  rw [value_grid _ z y u hi]
  exact (mem_iInter.mp lo (⟨I,Finset.mem_powerset.mpr hi⟩ : H.powerset)).2

end MRField.Arrays.Sequence
#print axioms MRField.Arrays.Sequence.realize_seen
