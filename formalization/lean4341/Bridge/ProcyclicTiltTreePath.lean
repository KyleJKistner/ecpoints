import Bridge.ProcyclicTiltTreeStep
import Bridge.ProcyclicTiltTreePrefix

/-!
# Prefix recurrences from the two numerical tests
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree
open Filter Finset
open scoped Topology Classical


open ECPoints.Drift
variable {Ω R : Type} [Fintype Ω] {m : ℕ}
    (f : Ω → Fin m → R) (H : ℕ → Ω → ℕ)

variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))

variable (C : Fin m → Subgroup G) (good : Ω → Prop)
local notation "μ₁" => fun i => probability p d π (C i)

def Tested : Prop :=
  ∀ i : Fin m, ∀ x, good x →
    |rate (slice f i.val x) (moving H i) - probability p d π (C i)| ≤ precision p d ∧
    (2 ≤ H i.val x → rate (slice f i.val x) (fun y => moving H i y ∧ rises H i y) ≤
      probability p d π (C i) / (p.val:ℚ)^2 + precision p d)

variable (hp : 3 ≤ p.val) (pos : ∀ i, C i ∈ Margin.active π)
    (known : Known f H)
    (delta : ∀ (i : Fin m) y, moving H i y → rises H i y ∨ H i.val y = H (i.val+1) y + 1)
    (tests : Tested f H p d π C good)

include hp pos known delta tests

theorem advance {r : Ω → ℕ} {t : List ℚ} (i : Fin m)
    (next : ∀ y, Exposure r good t (H (i.val+1) y) (slice f (i.val+1) y)) (x : Ω) :
    Exposure r good (lower (probability p d π (C i)) :: t) (H i.val x) (slice f i.val x) := by
  by_cases all : ∀ y ∈ slice f i.val x, ¬good y
  · exact .drop all
  push Not at all
  obtain ⟨y,hy,hg⟩ := all
  have obs := tests i y hg
  have same := known i.val i.isLt.le x
  rw [slice_same f _ x y hy,same y hy] at obs
  refine branch p d π (pos i) hp _ (moving H i) (rises H i) obs.1 obs.2 ?_ ?_ ?_
  · refine gather f H known i x (fun k => k = H i.val x + 1) ?_ (fun _ _ h => h) next
    intro z
    simp only [mem_filter,and_assoc]
    refine and_congr_right fun hz => ?_
    rw [moving,rises,same z hz]
    exact and_iff_right_of_imp fun h => by omega
  · refine resolve f H known i x _ ?_ (delta i) rfl next
    intro z
    simp only [mem_filter,and_assoc]
  · refine gather f H known i x (fun k => k = H i.val x) ?_ (fun _ _ h => h) next
    intro z
    simp only [mem_filter]
    refine and_congr_right fun hz => ?_
    rw [moving,same z hz,not_not]

theorem path (k : ℕ) (hk : k ≤ m) (x : Ω) :
    Exposure (H m) good (((List.ofFn (μ₁)).drop k).map lower)
      (H k x) (slice f k x) := by
  induction hk using Nat.decreasingInduction generalizing x with
  | self =>
    rw [List.drop_eq_nil_of_le (by simp),List.map_nil]
    exact final_step _ (known m le_rfl x)
  | of_succ k hk ih =>
    rw [List.drop_eq_getElem_cons (show k < (List.ofFn (μ₁)).length by simpa using hk),
      List.getElem_ofFn,List.map_cons]
    exact advance f H p d π C good hp pos known delta tests ⟨k,hk⟩ ih x

theorem assemble (x : Ω) :
    Exposure (H m) good ((List.ofFn (μ₁)).map lower) (H 0 x) univ := by
  simpa only [List.drop_zero,slice_zero] using
    path f H p d π C good hp pos known delta tests 0 (Nat.zero_le m) x

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.advance
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.path
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.assemble
