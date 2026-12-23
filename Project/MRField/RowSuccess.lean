import MRField.SmallerReal
import MRChecks.EvaluationLists

/-! # Good scalar tests give the full primal value and a nonzero dual value -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace MRField.Detection
open MRChecks MRChecks.ScalarRows MRChecks.EvaluationLists Module LinearMap
open scoped Classical
variable {G D I : Type} [Group G] [Group D] {p d : ℕ} [hp : Fact p.Prime]
    {φ : G →* D} {S Y : Space p φ} (χ : I → Functional S)
    (q : Lists S Y d) (σ : G)

theorem success (all : complete χ) (ok : ∀ i, value χ q i σ ≠ 0) :
    Function.Surjective (S.x σ) ∧ ∃ e, Y.x σ e ≠ 0 := by
  constructor
  · intro x
    by_contra nx
    obtain ⟨f,ne,hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (show x ∉ range (S.x σ) from nx) inferInstance
    obtain ⟨j,hj⟩ := all.2 f (fun h => ne (by simp [h]))
    apply ok (some j)
    funext i
    have h : f (S.x σ (q.primal j i)) ∈ (range (S.x σ)).map f :=
      Submodule.mem_map_of_mem (mem_range_self _ _)
    rw [hf] at h
    rw [value,ScalarRows.rows,hj]
    exact h
  by_contra! h
  apply ok none
  funext i
  rw [value,ScalarRows.rows,h,map_zero]
  rfl

abbrev indices (S : Space p φ) := {f : Functional S // f ≠ 0}

def tests (S : Space p φ) (j : indices S) : Functional S := j.val

theorem tests_all : complete (tests S) :=
  ⟨fun j => j.prop,fun f h => ⟨⟨f,h⟩,rfl⟩⟩

theorem selection [Fintype D] [Module.Finite (ZMod p) S.H]
    [Module.Finite (ZMod p) Y.H] [Fintype (Functional Y)]
    {M : ℝ} (hi : ∀ e, (∀ g, Y.x g e = 0) → e = 0)
    (hm : d + (Fintype.card D : ℝ) * finrank (ZMod p) S.H ≤ M)
    (hm' : (Fintype.card (Functional Y) : ℝ) * d +
      Fintype.card D * (finrank (ZMod p) Y.H : ℝ) ≤ M)
    (large : ∀ U, ScalarRows.stable S U → U ≠ ⊤ →
      M + finrank (ZMod p) (project S U).ker ≤ (finrank (ZMod p) S.E : ℝ))
    (large' : M ≤ (finrank (ZMod p) Y.E : ℝ)) :
    ∃ l : Lists S Y d, ∀ j, independent (value (tests S) l j) φ := by
  let lower : Set ℝ := {x | M + x ≤ finrank (ZMod p) S.E}
  obtain ⟨dy⟩ := dual Y hi hm'
  exact produce (tests S) tests_all (available S (lower := lower) hm large) dy
    (fun _ hr => hr) large'

end MRField.Detection
#print axioms MRField.Detection.success
#print axioms MRField.Detection.selection
